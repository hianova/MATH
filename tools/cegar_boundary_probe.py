#!/usr/bin/env python3
"""
Lightweight CEGAR Counterexample-Attribution & Discrete-Continuous Hybrid Ascent Kernel.

Pure Python 3 stdlib only (zero numpy/scipy, zero domain terminology).
Provides shared primitives for boundary falsification, predicate attribution,
and monotone integer-quantized search across downstream repositories.
"""

from __future__ import annotations

from dataclasses import dataclass
import json
import sys
from typing import Any, Callable


@dataclass(frozen=True)
class PredicateSpec:
    """Named regime predicate for CEGAR counterexample attribution."""

    name: str
    fn: Callable[[dict[str, Any]], bool]


def attribute_counterexample_predicate(
    train_rows: list[dict[str, Any]],
    adv_rows: list[dict[str, Any]],
    viol_indices: list[int],
    predicates: list[PredicateSpec],
    min_train_keep: int = 4,
    exclude: set[str] | None = None,
) -> tuple[PredicateSpec, dict[str, Any]] | None:
    """
    Decision-stump CEGAR counterexample attributer:
    select the predicate that blocks the largest fraction of violating counterexamples
    while retaining at least `min_train_keep` legitimate training instances.
    """
    if not viol_indices or not train_rows:
        return None
    excl = exclude or set()
    viol_set = set(viol_indices)
    viol_rows = [adv_rows[i] for i in viol_indices]
    pass_rows = [r for i, r in enumerate(adv_rows) if i not in viol_set]
    best: tuple[PredicateSpec, dict[str, Any]] | None = None
    best_score = -1e9

    for pred in predicates:
        if pred.name in excl:
            continue
        tr_kept = sum(1 for r in train_rows if pred.fn(r))
        if tr_kept < min_train_keep:
            continue
        viol_blocked = sum(1 for r in viol_rows if not pred.fn(r))
        if viol_blocked == 0:
            continue
        pass_kept = sum(1 for r in pass_rows if pred.fn(r))
        block_rate = viol_blocked / float(len(viol_rows))
        keep_rate = tr_kept / float(len(train_rows))
        adv_keep_rate = pass_kept / float(len(pass_rows)) if pass_rows else 1.0
        score = 2.0 * block_rate + 0.35 * keep_rate + 0.15 * adv_keep_rate
        if score > best_score or (
            abs(score - best_score) <= 1e-12
            and best is not None
            and pred.name < best[0].name
        ):
            best_score = score
            best = (
                pred,
                {
                    "predicate": pred.name,
                    "viol_blocked": viol_blocked,
                    "viol_total": len(viol_rows),
                    "train_kept": tr_kept,
                    "train_total": len(train_rows),
                    "score": round(score, 6),
                },
            )
    return best


def run_cegar_refinement_loop(
    train_rows: list[dict[str, Any]],
    adv_rows: list[dict[str, Any]],
    check_fn: Callable[[dict[str, Any]], bool],
    predicates: list[PredicateSpec],
    max_rounds: int = 3,
    min_train_keep: int = 4,
) -> dict[str, Any]:
    """
    Execute up to `max_rounds` of Counterexample-Guided Abstraction Refinement:
    candidate check -> adversarial violation audit -> predicate attribution.
    """
    active_preds: list[PredicateSpec] = []
    active_names: set[str] = set()
    history: list[dict[str, Any]] = []

    def _survives(row: dict[str, Any]) -> bool:
        return all(p.fn(row) for p in active_preds)

    cur_train = list(train_rows)
    cur_adv = list(adv_rows)

    for rnd in range(max_rounds + 1):
        cur_train = [r for r in train_rows if _survives(r)]
        cur_adv = [r for r in adv_rows if _survives(r)]
        viol_indices = [i for i, r in enumerate(cur_adv) if not check_fn(r)]
        if not viol_indices:
            history.append(
                {
                    "round": rnd,
                    "train_count": len(cur_train),
                    "adv_count": len(cur_adv),
                    "violations": 0,
                    "selected_predicate": None,
                    "stats": None,
                }
            )
            return {
                "closed": True,
                "rounds": rnd,
                "predicates_selected": [p.name for p in active_preds],
                "final_train_count": len(cur_train),
                "final_adv_count": len(cur_adv),
                "final_violations": 0,
                "history": history,
            }

        if rnd == max_rounds:
            history.append(
                {
                    "round": rnd,
                    "train_count": len(cur_train),
                    "adv_count": len(cur_adv),
                    "violations": len(viol_indices),
                    "selected_predicate": None,
                    "stats": None,
                }
            )
            break

        picked = attribute_counterexample_predicate(
            cur_train,
            cur_adv,
            viol_indices,
            predicates,
            min_train_keep=min_train_keep,
            exclude=active_names,
        )
        if picked is None:
            history.append(
                {
                    "round": rnd,
                    "train_count": len(cur_train),
                    "adv_count": len(cur_adv),
                    "violations": len(viol_indices),
                    "selected_predicate": None,
                    "stats": None,
                }
            )
            break

        pred, stats = picked
        active_preds.append(pred)
        active_names.add(pred.name)
        history.append(
            {
                "round": rnd,
                "train_count": len(cur_train),
                "adv_count": len(cur_adv),
                "violations": len(viol_indices),
                "selected_predicate": pred.name,
                "stats": stats,
            }
        )

    final_viols = sum(1 for r in cur_adv if not check_fn(r))
    return {
        "closed": final_viols == 0,
        "rounds": len(history) - 1,
        "predicates_selected": [p.name for p in active_preds],
        "final_train_count": len(cur_train),
        "final_adv_count": len(cur_adv),
        "final_violations": final_viols,
        "history": history,
    }


def searu_hybrid_ascent_int(
    init_vec: list[float],
    eval_smooth_and_grad: Callable[[list[float]], tuple[float, list[float]]],
    eval_exact_obj: Callable[[list[int]], float],
    max_steps: int = 80,
    step_size: float = 0.5,
    scale_quant: float = 1.0,
    dyadic_jumps: tuple[int, ...] = (1, 2, 4),
) -> tuple[list[int], float, dict[str, Any]]:
    """
    SEARU-style continuous-discrete hybrid ascent with monotone Lyapunov guard:
    alternates damped gradient steps with integer quantization and dyadic coordinate
    jumps, accepting integer states only when `eval_exact_obj` strictly improves.
    """
    x = list(init_vec)
    dim = len(x)

    def _quant(vec: list[float], mult: float) -> list[int]:
        return [int(round(v * mult)) for v in vec]

    best_int = _quant(x, scale_quant)
    best_obj = float(eval_exact_obj(best_int))
    accepts = 0
    lr = float(step_size)

    for step in range(max_steps):
        _, grad = eval_smooth_and_grad(x)
        x = [xi + lr * gi for xi, gi in zip(x, grad)]
        for mult in (scale_quant, scale_quant * 2.0):
            cand = _quant(x, mult)
            cand_obj = float(eval_exact_obj(cand))
            if cand_obj > best_obj + 1e-12:
                best_int = cand
                best_obj = cand_obj
                accepts += 1
        if step % 10 == 9:
            lr *= 0.85

    # Local dyadic coordinate refinement around best_int (monotone Lyapunov guard)
    for _sweep in range(3):
        improved = False
        for i in range(dim):
            for jmp in dyadic_jumps:
                for sign in (-1, 1):
                    cand = best_int[:]
                    cand[i] += sign * jmp
                    cand_obj = float(eval_exact_obj(cand))
                    if cand_obj > best_obj + 1e-12:
                        best_int = cand
                        best_obj = cand_obj
                        accepts += 1
                        improved = True
        if not improved:
            break

    return best_int, best_obj, {"steps": max_steps, "accepts": accepts, "best_obj": best_obj}


def _selftest() -> int:
    # 1. Synthetic CEGAR test: target predicate "a >= 3" and "b == 1"
    train = [{"a": a, "b": 1} for a in range(3, 9)]
    adv = [{"a": a, "b": b} for a in range(0, 9) for b in (0, 1)]
    preds = [
        PredicateSpec("a >= 1", lambda r: r["a"] >= 1),
        PredicateSpec("a >= 3", lambda r: r["a"] >= 3),
        PredicateSpec("b == 1", lambda r: r["b"] == 1),
    ]
    res = run_cegar_refinement_loop(
        train,
        adv,
        check_fn=lambda r: r["a"] >= 3 and r["b"] == 1,
        predicates=preds,
        max_rounds=3,
        min_train_keep=4,
    )
    assert res["closed"] and res["final_violations"] == 0, f"CEGAR failed: {res}"
    assert res["rounds"] <= 2, f"Expected <= 2 rounds, got {res['rounds']}"

    # 2. Synthetic hybrid integer ascent on -(z - target)^2 - 0.1 * |z|
    target = [5, -3, 2, 0]

    def _smooth(v: list[float]) -> tuple[float, list[float]]:
        val = sum(-((vi - ti) ** 2) for vi, ti in zip(v, target))
        grad = [-2.0 * (vi - ti) for vi, ti in zip(v, target)]
        return val, grad

    def _exact(iv: list[int]) -> float:
        return -sum((a - b) ** 2 for a, b in zip(iv, target)) - 0.05 * sum(abs(a) for a in iv)

    best_vec, best_val, info = searu_hybrid_ascent_int([0.0, 0.0, 0.0, 0.0], _smooth, _exact)
    assert best_vec == target and info["accepts"] > 0, f"SEARU ascent failed: {best_vec}, {info}"
    print(
        json.dumps(
            {
                "CEGAR_BOUNDARY_PROBE_SELFTEST": "PASS",
                "cegar_rounds": res["rounds"],
                "predicates": res["predicates_selected"],
                "searu_best_vec": best_vec,
                "searu_best_obj": best_val,
            }
        )
    )
    return 0


def main(argv: list[str] | None = None) -> int:
    args = argv if argv is not None else sys.argv[1:]
    if "--selftest" in args:
        return _selftest()
    print("Usage: cegar_boundary_probe.py --selftest")
    return 0


if __name__ == "__main__":
    sys.exit(main())
