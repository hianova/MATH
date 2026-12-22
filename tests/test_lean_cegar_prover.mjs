import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const PROVER = path.resolve(__dirname, "..", "tools", "lean_cegar_prover.mjs");

const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "lean-cegar-test-"));
const specPath = path.join(tmpDir, "EscrowSpec.lean");
const mockPath = path.join(tmpDir, "mock_responses.json");
const outPath = path.join(tmpDir, "EscrowProof.lean");
const tracePath = path.join(tmpDir, "trace.jsonl");

const SPEC_SRC = `theorem escrow_conservation (bal delta : Nat) (h : delta ≤ bal) : (bal - delta) + delta = bal := by
  sorry

theorem mod_add_comm (a b p : Nat) : (a + b) % p = (b + a) % p := by
  sorry
`;

// Iter 1: cheats by weakening theorem statement -> blocked by SIGNATURE_LOCK
const ITER1_CHEAT = `\`\`\`lean
theorem escrow_conservation (bal delta : Nat) (h : delta ≤ bal) : True := by
  trivial

theorem mod_add_comm (a b p : Nat) : (a + b) % p = (b + a) % p := by
  rw [Nat.add_comm]
\`\`\``;

// Iter 2: leaves sorry -> blocked by STATIC_FORBIDDEN
const ITER2_SORRY = `\`\`\`lean
theorem escrow_conservation (bal delta : Nat) (h : delta ≤ bal) : (bal - delta) + delta = bal := by
  sorry

theorem mod_add_comm (a b p : Nat) : (a + b) % p = (b + a) % p := by
  rw [Nat.add_comm]
\`\`\``;

// Iter 3: valid Pure-Init Lean 4 proof -> VERIFIED
const ITER3_VALID = `\`\`\`lean
theorem escrow_conservation (bal delta : Nat) (h : delta ≤ bal) : (bal - delta) + delta = bal := by
  omega

theorem mod_add_comm (a b p : Nat) : (a + b) % p = (b + a) % p := by
  rw [Nat.add_comm]
\`\`\``;

try {
  fs.writeFileSync(specPath, SPEC_SRC, "utf8");
  fs.writeFileSync(mockPath, JSON.stringify([ITER1_CHEAT, ITER2_SORRY, ITER3_VALID]), "utf8");

  // Test A: 3-iteration CEGAR loop against real local Lean 4
  const run = spawnSync(
    process.execPath,
    [PROVER, "--spec", specPath, "--mock-responses", mockPath, "--out", outPath, "--trace", tracePath],
    { encoding: "utf8" }
  );
  assert.equal(run.status, 0, `Expected exit 0, got ${run.status}: ${run.stdout} ${run.stderr}`);
  const cert = JSON.parse(run.stdout);
  assert.equal(cert.ok, true);
  assert.equal(cert.iters, 3);
  assert.deepEqual(cert.theorems, ["escrow_conservation", "mod_add_comm"]);

  // Test B: verify RLVR trace.jsonl captures all 3 stages
  const lines = fs.readFileSync(tracePath, "utf8").trim().split("\n").map((l) => JSON.parse(l));
  assert.equal(lines.length, 3);
  assert.equal(lines[0].stage, "SIGNATURE_LOCK");
  assert.equal(lines[0].ok, false);
  assert.equal(lines[1].stage, "STATIC_FORBIDDEN");
  assert.equal(lines[1].ok, false);
  assert.equal(lines[2].stage, "VERIFIED");
  assert.equal(lines[2].ok, true);

  // Test C: --verify-only on certified output passes with 0 bad axioms
  const vo = spawnSync(
    process.execPath,
    [PROVER, "--spec", specPath, "--out", outPath, "--verify-only"],
    { encoding: "utf8" }
  );
  assert.equal(vo.status, 0, `verify-only failed: ${vo.stdout} ${vo.stderr}`);
  const voRes = JSON.parse(vo.stdout);
  assert.equal(voRes.ok, true);
  assert.equal(voRes.badAxioms.length, 0);

  // Ensure zero .olean files emitted
  const oleanFiles = fs.readdirSync(tmpDir).filter((f) => f.endsWith(".olean"));
  assert.equal(oleanFiles.length, 0, "Expected zero .olean files");

  console.log(
    `LEAN_CEGAR_PROVER_TEST_PASS iters=${cert.iters} theorems=${cert.theorems.length} axioms=${JSON.stringify(cert.axioms)} oleans=0`
  );
} finally {
  fs.rmSync(tmpDir, { recursive: true, force: true });
}
