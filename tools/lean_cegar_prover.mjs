#!/usr/bin/env node
/**
 * MATH — Lean 4 CEGAR Proof Arbitrage Engine (zero deps, zero .olean)
 *
 * Pairs cheap OpenAI-compatible LLM APIs (DeepSeek / OpenRouter / Gemini Flash /
 * Cloudflare Workers AI / custom AI Gateway) with deterministic local Lean 4
 * verification:
 *   1. Static Forbidden Gate (no sorry / admit / axiom / unsafe / native_decide)
 *   2. Anti-Lobotomy Signature Lock (theorem names & types must match --spec)
 *   3. Real Lean 4 typecheck + #print axioms whitelist audit (no sorryAx)
 *   4. RLVR-ready trace.jsonl recording every attempt, error feedback & USD cost
 */

import { spawnSync } from "node:child_process";
import crypto from "node:crypto";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { pathToFileURL } from "node:url";

export const STANDARD_AXIOMS = new Set(["propext", "Classical.choice", "Quot.sound"]);

export const PROVIDERS = Object.freeze({
  deepseek: {
    baseUrl: "https://api.deepseek.com/v1/chat/completions",
    defaultModel: "deepseek-chat",
    envKey: "DEEPSEEK_API_KEY",
    inUsdPerM: 0.15,
    outUsdPerM: 0.60,
    note: "Best math/logic quality per dollar (off-peak + context caching)",
  },
  openrouter: {
    baseUrl: "https://openrouter.ai/api/v1/chat/completions",
    defaultModel: "deepseek/deepseek-chat",
    envKey: "OPENROUTER_API_KEY",
    inUsdPerM: 0.15,
    outUsdPerM: 0.60,
    note: "Single key with routing & fallback across DeepSeek / Gemini / Qwen",
  },
  gemini: {
    baseUrl: "https://generativelanguage.googleapis.com/v1beta/openai/chat/completions",
    defaultModel: "gemini-2.5-flash",
    envKey: "GEMINI_API_KEY",
    inUsdPerM: 0.15,
    outUsdPerM: 0.60,
    note: "1M context window for large specs & compiler traces",
  },
  cloudflare: {
    baseUrl: null, // built dynamically from CF_ACCOUNT_ID
    defaultModel: "@cf/qwen/qwen2.5-coder-32b-instruct",
    envKey: "CF_API_TOKEN",
    envAccount: "CF_ACCOUNT_ID",
    inUsdPerM: 0.10,
    outUsdPerM: 0.30,
    note: "Ultra-cheap edge hosting; best for simple omega/bv_decide or as AI Gateway",
  },
  custom: {
    baseUrl: null, // provided via --base-url
    defaultModel: "local-model",
    envKey: "LLM_API_KEY",
    inUsdPerM: 0.0,
    outUsdPerM: 0.0,
    note: "Any OpenAI-compatible endpoint (Cloudflare AI Gateway / vLLM / Ollama)",
  },
});

function defaultLeanBin() {
  if (process.env.LEAN_BIN) return process.env.LEAN_BIN;
  const elanLean = path.join(os.homedir(), ".elan", "bin", "lean");
  if (fs.existsSync(elanLean)) return elanLean;
  return "lean";
}

function sha256Hex(text) {
  return crypto.createHash("sha256").update(String(text || ""), "utf8").digest("hex");
}

export function stripLeanComments(src) {
  const s = String(src || "");
  let out = "";
  let i = 0;
  while (i < s.length) {
    if (s[i] === "-" && s[i + 1] === "-") {
      while (i < s.length && s[i] !== "\n") i += 1;
      continue;
    }
    if (s[i] === "/" && s[i + 1] === "-") {
      let depth = 1;
      i += 2;
      while (i < s.length && depth > 0) {
        if (s[i] === "/" && s[i + 1] === "-") {
          depth += 1;
          i += 2;
        } else if (s[i] === "-" && s[i + 1] === "/") {
          depth -= 1;
          i += 2;
        } else {
          if (s[i] === "\n") out += "\n";
          i += 1;
        }
      }
      out += " ";
      continue;
    }
    if (s[i] === '"') {
      out += s[i++];
      while (i < s.length) {
        if (s[i] === "\\" && i + 1 < s.length) {
          out += s[i++] + s[i++];
          continue;
        }
        const ch = s[i++];
        out += ch;
        if (ch === '"') break;
      }
      continue;
    }
    out += s[i++];
  }
  return out;
}

function normalizeWs(text) {
  return String(text || "").replace(/\s+/g, " ").trim();
}

export function extractTheoremSignatures(leanSrc) {
  const clean = stripLeanComments(leanSrc);
  const sigs = new Map();
  const lines = clean.split(/\r?\n/);
  const nsStack = [];

  for (let i = 0; i < lines.length; i += 1) {
    const rawLine = lines[i];
    const trimmed = rawLine.trim();
    const nsMatch = trimmed.match(/^namespace\s+([A-Za-z_][A-Za-z0-9_.'"]*)/);
    if (nsMatch) {
      nsStack.push(nsMatch[1]);
      continue;
    }
    const endMatch = trimmed.match(/^end(?:\s+([A-Za-z_][A-Za-z0-9_.'"]*))?\s*$/);
    if (endMatch && nsStack.length > 0) {
      nsStack.pop();
      continue;
    }
    const thmMatch = rawLine.match(/^\s*(?:(?:private|protected|noncomputable|unsafe)\s+)*(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_.'"]*)/);
    if (!thmMatch) continue;
    const shortName = thmMatch[1];
    const fullName = nsStack.length > 0 ? `${nsStack.join(".")}.${shortName}` : shortName;

    // Collect declaration header up to top-level ':='
    let acc = rawLine.slice(thmMatch[0].length);
    let li = i;
    let foundAssign = false;
    let sigPart = "";
    while (true) {
      let depth = 0;
      for (let k = 0; k < acc.length; k += 1) {
        const c = acc[k];
        if (c === "(" || c === "[" || c === "{") depth += 1;
        else if (c === ")" || c === "]" || c === "}") depth = Math.max(0, depth - 1);
        else if (depth === 0 && c === ":" && acc[k + 1] === "=") {
          sigPart = acc.slice(0, k);
          foundAssign = true;
          break;
        }
      }
      if (foundAssign) break;
      li += 1;
      if (li >= lines.length) break;
      acc += "\n" + lines[li];
    }
    sigs.set(fullName, normalizeWs(sigPart));
  }
  return sigs;
}

export function checkStaticForbidden(leanSrc, { allowNativeDecide = false } = {}) {
  const clean = stripLeanComments(leanSrc);
  const rules = [
    ["sorry", /\bsorry\b/],
    ["admit", /\badmit\b/],
    ["axiom", /^\s*(?:private\s+|protected\s+)?axiom\b/m],
    ["unsafe", /\bunsafe\b/],
    ["implemented_by", /@\[[^\]]*\bimplemented_by\b/],
    ["extern", /@\[[^\]]*\bextern\b/],
  ];
  if (!allowNativeDecide) {
    rules.push(["native_decide", /\bnative_decide\b/]);
  }
  const hits = [];
  for (const [label, rx] of rules) {
    if (rx.test(clean)) hits.push(label);
  }
  return {
    ok: hits.length === 0,
    hits,
    errorSummary: hits.length === 0 ? "" : `STATIC_FORBIDDEN: disallowed construct(s): ${hits.join(", ")}`,
  };
}

export function checkSignatureLock(specSrc, candSrc) {
  const specSigs = extractTheoremSignatures(specSrc);
  const candSigs = extractTheoremSignatures(candSrc);
  const mismatches = [];
  for (const [name, expectedSig] of specSigs.entries()) {
    if (!candSigs.has(name)) {
      mismatches.push(`missing theorem '${name}'`);
    } else if (candSigs.get(name) !== expectedSig) {
      mismatches.push(
        `signature drift on '${name}': expected "${expectedSig}", got "${candSigs.get(name)}"`
      );
    }
  }
  return {
    ok: mismatches.length === 0,
    theorems: [...specSigs.keys()],
    mismatches,
    errorSummary:
      mismatches.length === 0 ? "" : `SIGNATURE_LOCK: ${mismatches.join("; ")}`,
  };
}

export function extractLeanCode(text) {
  const raw = String(text || "").trim();
  const fenced = raw.match(/```(?:lean4?|lean)\s*\n([\s\S]*?)```/i);
  if (fenced) return fenced[1].trim() + "\n";
  const anyFence = raw.match(/```\s*\n([\s\S]*?)```/);
  if (anyFence) return anyFence[1].trim() + "\n";
  return raw + "\n";
}

export function verifyLeanSource(candSrc, theoremNames = [], leanBin = defaultLeanBin()) {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "math-cegar-lean-"));
  const tmpFile = path.join(tmpDir, "Candidate.lean");
  try {
    const axiomChecks = theoremNames.map((name) => `#print axioms ${name}`).join("\n");
    const fullSrc = axiomChecks ? `${candSrc}\n\n${axiomChecks}\n` : candSrc;
    fs.writeFileSync(tmpFile, fullSrc, "utf8");
    const cp = spawnSync(leanBin, [tmpFile], {
      encoding: "utf8",
      timeout: 60_000,
    });
    const stdout = cp.stdout || "";
    const stderr = cp.stderr || "";
    const combined = `${stdout}\n${stderr}`.trim();
    const axioms = [];
    const axiomRx = /'[^']+'\s+depends on axioms:\s*\[([^\]]*)\]/g;
    let m;
    while ((m = axiomRx.exec(combined)) !== null) {
      const items = m[1]
        .split(",")
        .map((s) => s.trim())
        .filter(Boolean);
      for (const ax of items) {
        if (!axioms.includes(ax)) axioms.push(ax);
      }
    }
    const badAxioms = axioms.filter((ax) => !STANDARD_AXIOMS.has(ax));
    const exitCode = cp.status ?? 1;
    const ok = exitCode === 0 && badAxioms.length === 0;
    let errorSummary = "";
    if (exitCode !== 0) {
      errorSummary = `LEAN_TYPECHECK_FAILED (exit=${exitCode}): ${combined.slice(0, 1200)}`;
    } else if (badAxioms.length > 0) {
      errorSummary = `AXIOM_AUDIT_FAILED: disallowed axiom(s): ${badAxioms.join(", ")}`;
    }
    return { ok, exitCode, stdout, stderr, axioms, badAxioms, errorSummary };
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

export function verifyAgainstSpec(specSrc, candSrc, { allowNativeDecide = false, leanBin = defaultLeanBin() } = {}) {
  const staticRes = checkStaticForbidden(candSrc, { allowNativeDecide });
  if (!staticRes.ok) {
    return { ok: false, stage: "STATIC_FORBIDDEN", errorSummary: staticRes.errorSummary, theorems: [], axioms: [], badAxioms: [] };
  }
  const sigRes = checkSignatureLock(specSrc, candSrc);
  if (!sigRes.ok) {
    return { ok: false, stage: "SIGNATURE_LOCK", errorSummary: sigRes.errorSummary, theorems: sigRes.theorems, axioms: [], badAxioms: [] };
  }
  const leanRes = verifyLeanSource(candSrc, sigRes.theorems, leanBin);
  if (!leanRes.ok) {
    const stage = leanRes.badAxioms.length > 0 ? "AXIOM_AUDIT" : "LEAN_TYPECHECK";
    return {
      ok: false,
      stage,
      errorSummary: leanRes.errorSummary,
      theorems: sigRes.theorems,
      axioms: leanRes.axioms,
      badAxioms: leanRes.badAxioms,
    };
  }
  return {
    ok: true,
    stage: "VERIFIED",
    errorSummary: "",
    theorems: sigRes.theorems,
    axioms: leanRes.axioms,
    badAxioms: [],
  };
}

function estimateCostUsd(providerCfg, promptTokens, completionTokens) {
  return (
    (promptTokens * providerCfg.inUsdPerM) / 1_000_000 +
    (completionTokens * providerCfg.outUsdPerM) / 1_000_000
  );
}

async function callOpenAiCompat({ baseUrl, apiKey, model, messages, providerCfg }) {
  const res = await fetch(baseUrl, {
    method: "POST",
    headers: {
      "Content-Type": "application/json",
      Authorization: `Bearer ${apiKey}`,
    },
    body: JSON.stringify({
      model,
      temperature: 0.2,
      messages,
    }),
  });
  if (!res.ok) {
    const body = await res.text();
    throw new Error(`LLM HTTP ${res.status}: ${body.slice(0, 400)}`);
  }
  const data = await res.json();
  const content = data?.choices?.[0]?.message?.content || "";
  const promptTokens = Number(data?.usage?.prompt_tokens || 0);
  const completionTokens = Number(data?.usage?.completion_tokens || 0);
  return {
    content,
    promptTokens,
    completionTokens,
    estUsd: estimateCostUsd(providerCfg, promptTokens, completionTokens),
  };
}

function resolveProviderConfig(opts) {
  const name = opts.provider || "openrouter";
  const cfg = PROVIDERS[name];
  if (!cfg) {
    throw new Error(`Unknown provider '${name}'. Valid: ${Object.keys(PROVIDERS).join(", ")}`);
  }
  let baseUrl = opts.baseUrl || cfg.baseUrl;
  if (name === "cloudflare" && !baseUrl) {
    const acct = process.env.CF_ACCOUNT_ID || "";
    if (!acct) throw new Error("CF_ACCOUNT_ID env var is required for --provider cloudflare");
    baseUrl = `https://api.cloudflare.com/client/v4/accounts/${acct}/ai/v1/chat/completions`;
  }
  if (!baseUrl) {
    throw new Error(`--base-url is required for --provider ${name}`);
  }
  const model = opts.model || cfg.defaultModel;
  const apiKey = process.env[cfg.envKey] || process.env.LLM_API_KEY || "";
  return { name, cfg, baseUrl, model, apiKey };
}

function appendTrace(tracePath, entry) {
  if (!tracePath) return;
  fs.mkdirSync(path.dirname(path.resolve(tracePath)), { recursive: true });
  fs.appendFileSync(tracePath, JSON.stringify(entry) + "\n", "utf8");
}

export async function runCegarProver(opts) {
  const specSrc = fs.readFileSync(opts.specPath, "utf8");
  const specHash = sha256Hex(specSrc);
  const leanBin = opts.leanBin || defaultLeanBin();
  const maxIters = Math.max(1, Number(opts.maxIters || 8));
  const mockList = opts.mockResponsesPath
    ? JSON.parse(fs.readFileSync(opts.mockResponsesPath, "utf8"))
    : null;
  const prov = mockList
    ? { name: "mock", cfg: PROVIDERS.custom, baseUrl: "mock://local", model: "mock-cegar", apiKey: "mock" }
    : resolveProviderConfig(opts);

  if (!mockList && !prov.apiKey) {
    throw new Error(`Missing API key env var (${prov.cfg.envKey}) for provider '${prov.name}'`);
  }

  const messages = [
    {
      role: "system",
      content:
        "You are a Lean 4 formal proof assistant. Output ONLY one complete ```lean ... ``` code block " +
        "that preserves EVERY theorem/lemma name and exact type signature from the spec, uses Pure-Init Lean 4, " +
        "and contains NO sorry, admit, axiom, unsafe, or native_decide.",
    },
    {
      role: "user",
      content: `Prove every theorem in the following Lean 4 spec:\n\n\`\`\`lean\n${specSrc}\n\`\`\``,
    },
  ];

  let totalUsd = 0;
  let lastResult = null;
  let lastCode = "";

  for (let iter = 1; iter <= maxIters; iter += 1) {
    let llmResp;
    if (mockList) {
      const idx = Math.min(iter - 1, mockList.length - 1);
      const item = mockList[idx];
      const text = typeof item === "string" ? item : String(item?.content || "");
      llmResp = {
        content: text,
        promptTokens: Number(item?.prompt_tokens || 200),
        completionTokens: Number(item?.completion_tokens || 120),
        estUsd: 0,
      };
    } else {
      llmResp = await callOpenAiCompat({
        baseUrl: prov.baseUrl,
        apiKey: prov.apiKey,
        model: prov.model,
        messages,
        providerCfg: prov.cfg,
      });
    }

    totalUsd += llmResp.estUsd;
    const candSrc = extractLeanCode(llmResp.content);
    lastCode = candSrc;
    const verdict = verifyAgainstSpec(specSrc, candSrc, {
      allowNativeDecide: Boolean(opts.allowNativeDecide),
      leanBin,
    });
    lastResult = verdict;

    appendTrace(opts.tracePath, {
      iter,
      ts: new Date().toISOString(),
      provider: prov.name,
      model: prov.model,
      stage: verdict.stage,
      ok: verdict.ok,
      prompt_tokens: llmResp.promptTokens,
      completion_tokens: llmResp.completionTokens,
      est_usd: Number(llmResp.estUsd.toFixed(6)),
      error_summary: verdict.errorSummary,
      sha256: sha256Hex(candSrc),
    });

    if (verdict.ok) {
      if (opts.outPath) {
        fs.mkdirSync(path.dirname(path.resolve(opts.outPath)), { recursive: true });
        fs.writeFileSync(opts.outPath, candSrc, "utf8");
      }
      return {
        ok: true,
        provider: prov.name,
        model: prov.model,
        iters: iter,
        spec_sha256: specHash,
        proof_sha256: sha256Hex(candSrc),
        total_est_usd: Number(totalUsd.toFixed(6)),
        theorems: verdict.theorems,
        axioms: verdict.axioms,
      };
    }

    messages.push({ role: "assistant", content: llmResp.content });
    messages.push({
      role: "user",
      content:
        `Verification failed at stage ${verdict.stage}:\n${verdict.errorSummary}\n\n` +
        "Fix the proof and output ONLY one complete ```lean ... ``` block preserving all exact theorem signatures.",
    });
  }

  return {
    ok: false,
    provider: prov.name,
    model: prov.model,
    iters: maxIters,
    spec_sha256: specHash,
    proof_sha256: sha256Hex(lastCode),
    total_est_usd: Number(totalUsd.toFixed(6)),
    stage: lastResult?.stage || "EXHAUSTED",
    error_summary: lastResult?.errorSummary || "Exhausted max iterations",
  };
}

function parseCliArgs(argv) {
  const opts = {
    specPath: "",
    provider: "openrouter",
    model: "",
    baseUrl: "",
    maxIters: 8,
    outPath: "",
    tracePath: "",
    mockResponsesPath: "",
    allowNativeDecide: false,
    verifyOnly: false,
    listProviders: false,
  };
  for (let i = 0; i < argv.length; i += 1) {
    const a = argv[i];
    if (a === "--spec" && i + 1 < argv.length) opts.specPath = argv[++i];
    else if (a === "--provider" && i + 1 < argv.length) opts.provider = argv[++i];
    else if (a === "--model" && i + 1 < argv.length) opts.model = argv[++i];
    else if (a === "--base-url" && i + 1 < argv.length) opts.baseUrl = argv[++i];
    else if (a === "--max-iters" && i + 1 < argv.length) opts.maxIters = Number(argv[++i]) || 8;
    else if (a === "--out" && i + 1 < argv.length) opts.outPath = argv[++i];
    else if (a === "--trace" && i + 1 < argv.length) opts.tracePath = argv[++i];
    else if (a === "--mock-responses" && i + 1 < argv.length) opts.mockResponsesPath = argv[++i];
    else if (a === "--allow-native-decide") opts.allowNativeDecide = true;
    else if (a === "--verify-only") opts.verifyOnly = true;
    else if (a === "--list-providers") opts.listProviders = true;
  }
  return opts;
}

async function main() {
  const opts = parseCliArgs(process.argv.slice(2));
  if (opts.listProviders) {
    process.stdout.write(JSON.stringify(PROVIDERS, null, 2) + "\n");
    process.exit(0);
  }
  if (!opts.specPath) {
    process.stderr.write("Usage: lean_cegar_prover.mjs --spec <file.lean> [--provider openrouter|deepseek|gemini|cloudflare|custom] [--model <id>] [--out <proof.lean>] [--trace <trace.jsonl>] [--verify-only]\n");
    process.exit(2);
  }
  if (opts.verifyOnly) {
    const specSrc = fs.readFileSync(opts.specPath, "utf8");
    const candPath = opts.outPath || opts.specPath;
    const candSrc = fs.readFileSync(candPath, "utf8");
    const res = verifyAgainstSpec(specSrc, candSrc, { allowNativeDecide: opts.allowNativeDecide });
    process.stdout.write(JSON.stringify(res, null, 2) + "\n");
    process.exit(res.ok ? 0 : 2);
  }
  const cert = await runCegarProver(opts);
  process.stdout.write(JSON.stringify(cert, null, 2) + "\n");
  process.exit(cert.ok ? 0 : 2);
}

if (process.argv[1] && import.meta.url === pathToFileURL(path.resolve(process.argv[1])).href) {
  main().catch((err) => {
    process.stderr.write(`[LEAN-CEGAR-PROVER] error: ${err.message}\n`);
    process.exit(1);
  });
}
