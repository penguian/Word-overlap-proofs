#!/usr/bin/env python3
"""
Stage 11 Probe 1b: Adversarial Stage 3 PySAT probes for H3.1 (`R3Case2`) and H3.2 (`HitsGap` / `SelfPeriodExcision`).

Explicitly forces:
  - H3.1 (R3Case2 forced): `DoubleShiftTrigger` with `∃ p : 0 < p < mY - (mX - d₂)` such that `SelfOverlap Y p`.
    Checks whether simultaneous `(deleteFactor (mX - q0) q0 X, deleteFactor 0 q0 Y)` (`q0 = d₂ - d₁`)
    preserves `TwoSidedInv3` (`q in {3, 4}`).
  - H3.2a (`SelfPeriodExcision` branch): minimal `TargetSelfOverlap X dstar pX` with non-empty gap (`mX - pX < pX`),
    at least one `TargetCrossOverlap` hitting the gap, and NO two same-region `TargetCrossOverlap`s hitting the gap.
    Checks whether raw `deleteFactor 0 pX X` (prefix), `deleteFactor (mX - pX) pX X` (suffix), or either preserves `TwoSidedInv3`.
  - H3.2b (Violating `SelfPeriodPrefixTrigger` HitsGap guard): minimal `TargetSelfOverlap X dstar pX` with non-empty gap,
    and two same-region `TargetCrossOverlap`s `d₁ < d₂` both hitting the gap.
    Checks whether raw prefix/suffix drop of `pX` preserves `TwoSidedInv3`.
"""

from __future__ import annotations

import sys
import time
from pathlib import Path

from pysat.solvers import Cadical195

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

from stage11_multi_target_triggers import (  # noqa: E402
    add_target_cross_var,
    add_target_self_var,
    build_two_sided_cnf,
    check_double_shift_trigger,
    check_self_period_trigger_raw,
    check_two_sided_inv,
    delete_factor,
    fmt_word,
    hits_gap,
    same_region,
    self_overlap,
)


def main() -> None:
    t0 = time.monotonic()

    # Sanity check on known satisfiable instance
    cnf_chk, _, _, _, _, _, dec_chk, _ = build_two_sided_cnf(6, 6, 1, q=4, blocked_cols=(0, 1, 2))
    with Cadical195(bootstrap_with=cnf_chk.clauses) as sc:
        assert sc.solve(), "Sanity check failed!"
        Xw, Yw = dec_chk(sc.get_model())
        assert check_two_sided_inv(Xw, Yw, 1)[0], f"Sanity verifier failed on {Xw}, {Yw}"
    print(f"Sanity check OK: ({fmt_word(Xw)}, {fmt_word(Yw)})\n")

    for q in (3, 4):
        print(f"================ q = {q} (blocked={{0,1,2}}) ================")
        h31_tested = h31_pass = h31_fail = 0
        h31_ex = []

        h32a_tested = h32a_pref = h32a_suff = h32a_either = h32a_none = 0
        h32a_ex = []

        h32b_tested = h32b_pref = h32b_suff = h32b_either = h32b_none = 0
        h32b_ex = []

        pairs = []
        for dstar in (1, 2):
            for mX in range(2 * dstar + 3, 2 * dstar + 8):
                for mY in range(2 * dstar + 1, mX + 1):
                    pairs.append((dstar, mX, mY))

        MAX_MODELS = 10

        for dstar, mX, mY in pairs:
            M = mX - mY

            # ---- H3.1: Forced R3Case2 ----
            if mY >= 2 and M + 2 < mX:
                for d2 in range(M + 2, mX):
                    max_pY = mY - (mX - d2) - 1
                    if max_pY < 1:
                        continue
                    cnf, pool, sym, fm_x, fm_y, fm_c, decode, block_cl = build_two_sided_cnf(
                        mX, mY, dstar, q=q, blocked_cols=(0, 1, 2)
                    )
                    # No TargetCrossOverlap in [0, M]
                    for d in range(0, M + 1):
                        cnf.append([-add_target_cross_var(cnf, pool, sym, fm_c, mX, mY, q, d)])
                    # TargetCrossOverlap at d2 and some d1 in (M, d2)
                    sc_d2 = add_target_cross_var(cnf, pool, sym, fm_c, mX, mY, q, d2)
                    cnf.append([sc_d2])
                    sc_lt = [add_target_cross_var(cnf, pool, sym, fm_c, mX, mY, q, d) for d in range(M + 1, d2)]
                    cnf.append(sc_lt)
                    # No SelfOverlap X p for 0 < p <= d2
                    for p in range(1, min(d2 + 1, mX)):
                        cnf.append([-fm_x(p)])
                    # R3Case2: exists p in [1, max_pY] with SelfOverlap Y p
                    cnf.append([fm_y(p) for p in range(1, max_pY + 1)])

                    with Cadical195(bootstrap_with=cnf.clauses) as s:
                        seen = 0
                        while seen < MAX_MODELS and s.solve():
                            X, Y = decode(s.get_model())
                            s.add_clause(block_cl(X, Y))
                            if not check_two_sided_inv(X, Y, dstar, (0, 1, 2))[0]:
                                continue
                            trig = check_double_shift_trigger(X, Y)
                            if trig is None:
                                continue
                            t1, t2 = trig
                            rem = mX - t2
                            if not any(self_overlap(Y, p) for p in range(1, mY - rem)):
                                continue
                            seen += 1
                            h31_tested += 1
                            q0 = t2 - t1
                            Xp = delete_factor(X, mX - q0, q0)
                            Yp = delete_factor(Y, 0, q0)
                            ok2, r2 = check_two_sided_inv(Xp, Yp, dstar, (0, 1, 2))
                            if ok2:
                                h31_pass += 1
                            else:
                                h31_fail += 1
                                if len(h31_ex) < 3:
                                    h31_ex.append((dstar, mX, mY, fmt_word(X), fmt_word(Y), t1, t2, r2))

            # ---- H3.2a / H3.2b: Non-empty gap minimal TargetSelfOverlap ----
            for pX in range(mX // 2 + 1, mX - 2 * dstar):
                # Ensure non-empty gap: mX - pX < pX is guaranteed by pX > mX // 2
                gap_ds = [d for d in range(-(mY - 1), mX) if hits_gap(mX, mY, pX, d)]
                if not gap_ds:
                    continue
                for mode in ("a", "b"):
                    if mode == "b" and len(gap_ds) < 2:
                        continue
                    cnf, pool, sym, fm_x, fm_y, fm_c, decode, block_cl = build_two_sided_cnf(
                        mX, mY, dstar, q=q, blocked_cols=(0, 1, 2)
                    )
                    cnf.append([add_target_self_var(cnf, pool, sym, fm_x, mX, q, dstar, pX)])
                    for p in range(1, pX):
                        cnf.append([-fm_x(p)])
                    sc_gap = {d: add_target_cross_var(cnf, pool, sym, fm_c, mX, mY, q, d) for d in gap_ds}
                    if mode == "a":
                        cnf.append([sc_gap[d] for d in gap_ds])
                        for i in range(len(gap_ds)):
                            for j in range(i + 1, len(gap_ds)):
                                if same_region(mX, mY, gap_ds[i], gap_ds[j]):
                                    cnf.append([-sc_gap[gap_ds[i]], -sc_gap[gap_ds[j]]])
                    else:
                        same_pairs = []
                        for i in range(len(gap_ds)):
                            for j in range(i + 1, len(gap_ds)):
                                if same_region(mX, mY, gap_ds[i], gap_ds[j]):
                                    pv = pool.id(("srp", gap_ds[i], gap_ds[j]))
                                    cnf.append([-pv, sc_gap[gap_ds[i]]])
                                    cnf.append([-pv, sc_gap[gap_ds[j]]])
                                    cnf.append([pv, -sc_gap[gap_ds[i]], -sc_gap[gap_ds[j]]])
                                    same_pairs.append(pv)
                        if not same_pairs:
                            continue
                        cnf.append(same_pairs)

                    with Cadical195(bootstrap_with=cnf.clauses) as s:
                        seen = 0
                        while seen < MAX_MODELS and s.solve():
                            X, Y = decode(s.get_model())
                            s.add_clause(block_cl(X, Y))
                            if not check_two_sided_inv(X, Y, dstar, (0, 1, 2))[0]:
                                continue
                            if check_self_period_trigger_raw(X, Y, dstar) != pX:
                                continue
                            seen += 1
                            ok_p, r_p = check_two_sided_inv(delete_factor(X, 0, pX), Y, dstar, (0, 1, 2))
                            ok_s, r_s = check_two_sided_inv(delete_factor(X, mX - pX, pX), Y, dstar, (0, 1, 2))
                            if mode == "a":
                                h32a_tested += 1
                                if ok_p:
                                    h32a_pref += 1
                                if ok_s:
                                    h32a_suff += 1
                                if ok_p or ok_s:
                                    h32a_either += 1
                                else:
                                    h32a_none += 1
                                    if len(h32a_ex) < 3:
                                        h32a_ex.append((dstar, mX, mY, pX, fmt_word(X), fmt_word(Y), r_p, r_s))
                            else:
                                h32b_tested += 1
                                if ok_p:
                                    h32b_pref += 1
                                if ok_s:
                                    h32b_suff += 1
                                if ok_p or ok_s:
                                    h32b_either += 1
                                else:
                                    h32b_none += 1
                                    if len(h32b_ex) < 3:
                                        h32b_ex.append((dstar, mX, mY, pX, fmt_word(X), fmt_word(Y), r_p, r_s))

        print(f"  H3.1 (R3Case2 forced): tested={h31_tested}, pass={h31_pass}, fail={h31_fail}")
        for ex in h31_ex:
            print("    FAIL EX:", ex)
        print(f"  H3.2a (SelfPeriodExcision non-empty gap, HitsGap uniq): tested={h32a_tested}, pref={h32a_pref}, suff={h32a_suff}, either={h32a_either}, none={h32a_none}")
        for ex in h32a_ex:
            print("    FAIL EX:", ex)
        print(f"  H3.2b (non-empty gap, same-region HitsGap pair): tested={h32b_tested}, pref={h32b_pref}, suff={h32b_suff}, either={h32b_either}, none={h32b_none}")
        for ex in h32b_ex:
            print("    FAIL EX:", ex)
        print()

    print(f"Elapsed: {time.monotonic() - t0:.2f}s")


if __name__ == "__main__":
    main()
