#!/usr/bin/env python3
"""
Analysis of minimum-period peeling (Move 1), single-character truncation on
unbordered-diagonal cores (Move 2), and hybrid peeling vs. reverse-M2_own
peeling on rectangular correlation matrices (mX >= mY).
"""

from __future__ import annotations

from collections import Counter
import time

from sat_timeout import solve_cadical_with_timeout
from stage4_unequal_len_sat_probes import (
    add_min_deg_guard,
    add_unequal_comp_dist_vars,
    add_unequal_per_entry_g2_to_vstar,
    analyze_unequal_matrix_pure_python,
    encode_unequal_g2_base,
    extract_mbits,
    format_unequal_witness,
    unequal_len,
)
from stage5_unequal_len_deep_probes import _min_coloring, _rgfs, _unequal_mbits_from_words


def _min_period(W: tuple[int, ...] | str) -> int:
    m = len(W)
    for p in range(1, m):
        if all(W[p + j] == W[j] for j in range(m - p)):
            return p
    return m


def _canon_part(labels) -> tuple[int, ...]:
    mp = {}
    return tuple(mp.setdefault(x, len(mp)) for x in labels)


def _all_canonical_4colorings(mA: int, mB: int, M_bits: dict[tuple[int, int], bool]):
    real, comps, _, adj, _, raw_clauses, _ = analyze_unequal_matrix_pure_python(mA, mB, M_bits)
    assert real
    classes = sorted(adj.keys())
    idx = {c: i for i, c in enumerate(classes)}
    k = len(classes)
    g2_edges = sorted({(min(idx[u], idx[v]), max(idx[u], idx[v])) for u in classes for v in adj[u] if u < v})
    h_clauses = [[(idx[u], idx[v]) for u, v in sorted(cl)] for _, _, cl in raw_clauses if len(cl) >= 2]
    adj_idx = [set() for _ in range(k)]
    for u, v in g2_edges:
        adj_idx[u].add(v)
        adj_idx[v].add(u)

    results = []
    assign = [-1] * k

    def bt(pos: int, max_used: int) -> None:
        if pos == k:
            if all(any(assign[a] != assign[b] for a, b in cl) for cl in h_clauses):
                X_col = tuple(assign[idx[comps[i]]] for i in range(mA))
                Y_col = tuple(assign[idx[comps[mA + j]]] for j in range(mB))
                results.append((X_col, Y_col))
            return
        for c in range(min(4, max_used + 2)):
            if any(assign[nb] == c for nb in adj_idx[pos] if nb < pos):
                continue
            assign[pos] = c
            ok = True
            for cl in h_clauses:
                if all(assign[a] != -1 and assign[b] != -1 for a, b in cl):
                    if not any(assign[a] != assign[b] for a, b in cl):
                        ok = False
                        break
            if ok:
                bt(pos + 1, max(max_used, c))
            assign[pos] = -1

    bt(0, -1)
    return results


def _fmt(w: tuple[int, ...]) -> str:
    alpha = "abcdefghijklmnopqrstuvwxyz"
    return "".join(alpha[c] for c in w)


def experiment_1_period_peeling() -> None:
    print("=== Experiment 1: Minimum-Period Peeling (Move 1: X -> X[:p_X], mX + mY <= 9) ===", flush=True)
    t0 = time.monotonic()
    part_stats = Counter()
    qmin_stats = Counter()
    ext_stats = Counter()
    rev_stats = Counter()
    iter_stats = Counter()

    ex_coarsen = []
    ex_refine = []
    ex_qinc = []
    ex_qdec = []
    ex_some_tail = []
    ex_some_c1 = []
    ex_no_ext = []
    ex_rev_fail = []
    ex_iter = []

    for mX in range(2, 7):
        for mY in range(1, 7):
            if mX + mY > 9:
                continue
            seen = set()
            for w in _rgfs(mX + mY):
                X, Y = w[:mX], w[mX:]
                pX = _min_period(X)
                if pX >= mX:
                    continue
                M = _unequal_mbits_from_words(X, Y)
                sig = tuple(M[(E, s)] for E in range(4) for s in range(unequal_len(E, mX, mY)))
                if sig in seen:
                    continue
                seen.add(sig)

                X0 = X[:pX]
                pX0 = _min_period(X0)
                iter_stats["still_bordered_after_1_step" if pX0 < pX else "unbordered_after_1_step"] += 1
                if pX0 < pX and len(ex_iter) < 3:
                    ex_iter.append((_fmt(X), pX, _fmt(X0), pX0, _fmt(Y)))

                M0 = _unequal_mbits_from_words(X0, Y)
                r_full, comps, _, adj, _, raw_cl, (qx, qy) = analyze_unequal_matrix_pure_python(mX, mY, M)
                r_0, comps0, _, adj0, _, raw_cl0, (qx0, qy0) = analyze_unequal_matrix_pure_python(pX, mY, M0)
                assert r_full and r_0

                # Partition comparison on shared domain (0..pX-1) U Y
                pf = _canon_part(comps[:pX] + comps[mX:])
                p0 = _canon_part(comps0)
                kf, k0 = len(set(pf)), len(set(p0))
                if pf == p0:
                    part_stats["iso"] += 1
                elif kf < k0:
                    part_stats["coarsen(k_full<k0)"] += 1
                    if len(ex_coarsen) < 3:
                        ex_coarsen.append((mX, mY, pX, qx, qy, k0, kf, pf, p0))
                elif kf > k0:
                    part_stats["refine(k_full>k0)"] += 1
                    if len(ex_refine) < 3:
                        ex_refine.append((mX, mY, pX, qx, qy, k0, kf, pf, p0))
                else:
                    part_stats["same_k_diff_part"] += 1

                # Exact q_min comparison
                def get_qmin(classes_adj, clauses_raw):
                    cs = sorted(classes_adj.keys())
                    idx = {c: i for i, c in enumerate(cs)}
                    g2e = sorted({(min(idx[u], idx[v]), max(idx[u], idx[v])) for u in cs for v in classes_adj[u] if u < v})
                    hcl = [[(idx[u], idx[v]) for u, v in sorted(cl)] for _, _, cl in clauses_raw if len(cl) >= 2]
                    return _min_coloring(len(cs), g2e, hcl)

                q_full = get_qmin(adj, raw_cl)
                q_0 = get_qmin(adj0, raw_cl0)
                if q_full > q_0:
                    qmin_stats["q_full > q0"] += 1
                    if len(ex_qinc) < 3:
                        ex_qinc.append((mX, mY, pX, qx, qy, q_0, q_full))
                elif q_full < q_0:
                    qmin_stats["q_full < q0"] += 1
                    if len(ex_qdec) < 3:
                        ex_qdec.append((mX, mY, pX, qx, qy, q_0, q_full))
                else:
                    qmin_stats["q_full == q0"] += 1

                # Forward periodic 4-colouring extension: M(X0, Y) -> M(X, Y)
                cols0 = _all_canonical_4colorings(pX, mY, M0)
                ok_cnt = 0
                fail_extra1 = 0
                fail_tail0 = 0
                for X0c, Yc in cols0:
                    Xc = tuple(X0c[i % pX] for i in range(mX))
                    M_ext = _unequal_mbits_from_words(Xc, Yc)
                    if M_ext == M:
                        ok_cnt += 1
                    else:
                        # Why did it fail? Compare 1-bits vs 0-bits of M
                        if any(M[k] and not M_ext[k] for k in M):
                            fail_extra1 += 1
                        else:
                            fail_tail0 += 1

                if ok_cnt == 0:
                    ext_stats["NO_extend"] += 1
                    ex_no_ext.append((mX, mY, pX, qx, qy, len(cols0)))
                elif ok_cnt == len(cols0):
                    ext_stats["ALL_extend"] += 1
                else:
                    ext_stats["SOME_extend"] += 1
                    if fail_extra1 > 0 and len(ex_some_c1) < 3:
                        ex_some_c1.append((mX, mY, pX, qx, qy, ok_cnt, len(cols0), fail_extra1, fail_tail0))
                    elif fail_tail0 > 0 and len(ex_some_tail) < 3:
                        ex_some_tail.append((mX, mY, pX, qx, qy, ok_cnt, len(cols0), fail_tail0))

                # Reverse restriction: M(X, Y) 4-colouring -> (X[:pX], Y) vs M(X0, Y)
                cols_full = _all_canonical_4colorings(mX, mY, M)
                rev_ok = 0
                for Xc, Yc in cols_full:
                    if _unequal_mbits_from_words(Xc[:pX], Yc) == M0:
                        rev_ok += 1
                if rev_ok == len(cols_full):
                    rev_stats["ALL_restrict_ok"] += 1
                elif rev_ok == 0:
                    rev_stats["NO_restrict_ok"] += 1
                    if len(ex_rev_fail) < 3:
                        ex_rev_fail.append((mX, mY, pX, qx, qy, qx0, qy0))
                else:
                    rev_stats["SOME_restrict_ok"] += 1
                    if len(ex_rev_fail) < 3:
                        ex_rev_fail.append((mX, mY, pX, qx, qy, qx0, qy0))

    print(f"  Completed in {time.monotonic()-t0:.2f}s | total periodic matrices={sum(part_stats.values())}")
    print(f"  Partition comparison (restricted to X[:pX] U Y): {dict(part_stats)}")
    print(f"  q_min comparison (M vs M0): {dict(qmin_stats)}")
    print(f"  Forward periodic 4-col extension (M0 -> M): {dict(ext_stats)}")
    print(f"  Reverse truncation (M -> M0): {dict(rev_stats)}")
    print(f"  Iterated Move 1 (does X[:pX] stay bordered?): {dict(iter_stats)}")
    for lbl, lst in [
        ("Partition coarsen (k_full < k0)", ex_coarsen),
        ("Partition refine (k_full > k0)", ex_refine),
        ("q_min increases (q_full > q0)", ex_qinc),
        ("q_min decreases (q_full < q0)", ex_qdec),
        ("Forward SOME_extend due to lost 1-bit at s>=pX", ex_some_c1),
        ("Forward SOME_extend due to tail 0-bits", ex_some_tail),
        ("Reverse restriction fails M(X[:pX], Y) != M0", ex_rev_fail),
        ("Iterated Move 1 cascade", ex_iter),
    ]:
        if lst:
            print(f"  Sample [{lbl}]: {lst[:2]}")
    if ex_no_ext:
        print(f"  NO_extend examples: {ex_no_ext[:5]}")


def experiment_2_single_char_peeling() -> None:
    print("\n=== Experiment 2: Move 2 (Single-Char Truncation on Unbordered-Diagonal Cores, mX>=mY>=2, mX+mY<=8) ===", flush=True)
    t0 = time.monotonic()
    total_unb = 0
    trunc_bordered = Counter()
    part_xright = Counter()
    ext_xright = Counter()
    any4_stats = Counter()
    rev_xright = Counter()

    ex_no_xright = []
    ex_no_all4 = []
    ex_some_xright = []
    ex_part_distort = []

    def test_one_deletion(X, Y, M, mode: str):
        mX, mY = len(X), len(Y)
        if mode == "X[:-1]":
            Xt, Yt = X[:-1], Y
            def keep_full(comps):
                return comps[: mX - 1] + comps[mX:]
            add_right = True
            on_X = True
        elif mode == "X[1:]":
            Xt, Yt = X[1:], Y
            def keep_full(comps):
                return comps[1:mX] + comps[mX:]
            add_right = False
            on_X = True
        elif mode == "Y[:-1]":
            Xt, Yt = X, Y[:-1]
            def keep_full(comps):
                return comps[:mX] + comps[mX : mX + mY - 1]
            add_right = True
            on_X = False
        else:  # Y[1:]
            Xt, Yt = X, Y[1:]
            def keep_full(comps):
                return comps[:mX] + comps[mX + 1 :]
            add_right = False
            on_X = False

        Mt = _unequal_mbits_from_words(Xt, Yt)
        cols_t = _all_canonical_4colorings(len(Xt), len(Yt), Mt)
        ok_cnt = 0
        for Xtc, Ytc in cols_t:
            # Test appending/prepending any colour in 0..3
            extends = False
            for c in range(4):
                if on_X:
                    Xn = (Xtc + (c,)) if add_right else ((c,) + Xtc)
                    Yn = Ytc
                else:
                    Xn = Xtc
                    Yn = (Ytc + (c,)) if add_right else ((c,) + Ytc)
                if _unequal_mbits_from_words(Xn, Yn) == M:
                    extends = True
                    break
            if extends:
                ok_cnt += 1
        return Mt, cols_t, ok_cnt, keep_full

    for mX in range(2, 7):
        for mY in range(2, mX + 1):
            if mX + mY > 8:
                continue
            seen = set()
            for w in _rgfs(mX + mY):
                X, Y = w[:mX], w[mX:]
                M = _unequal_mbits_from_words(X, Y)
                # Filter: strictly unbordered diagonal (XX_{>0} == 0 and YY_{>0} == 0)
                if any(M[(0, s)] for s in range(1, mX)) or any(M[(3, s)] for s in range(1, mY)):
                    continue
                sig = tuple(M[(E, s)] for E in range(4) for s in range(unequal_len(E, mX, mY)))
                if sig in seen:
                    continue
                seen.add(sig)
                total_unb += 1

                _, comps, _, _, _, _, (qx, qy) = analyze_unequal_matrix_pure_python(mX, mY, M)
                # Test X[:-1] in detail
                Mt, cols_t, ok_cnt, keep_full = test_one_deletion(X, Y, M, "X[:-1]")
                is_t_bord = (_min_period(X[:-1]) < mX - 1)
                trunc_bordered["X[:-1]_becomes_bordered" if is_t_bord else "X[:-1]_stays_unbordered"] += 1

                _, comps_t, _, _, _, _, _ = analyze_unequal_matrix_pure_python(mX - 1, mY, Mt)
                pf = _canon_part(keep_full(comps))
                pt = _canon_part(comps_t)
                kf, kt = len(set(pf)), len(set(pt))
                if pf == pt:
                    part_xright["iso"] += 1
                elif kf < kt:
                    part_xright["k_full < k_trunc (lost merge)"] += 1
                    if len(ex_part_distort) < 3:
                        ex_part_distort.append((mX, mY, qx, qy, kt, kf))
                elif kf > kt:
                    part_xright["k_full > k_trunc (spurious merge)"] += 1
                    if len(ex_part_distort) < 3:
                        ex_part_distort.append((mX, mY, qx, qy, kt, kf))
                else:
                    part_xright["same_k_diff_part"] += 1

                if ok_cnt == 0:
                    ext_xright["NO_extend"] += 1
                    if len(ex_no_xright) < 4:
                        ex_no_xright.append((mX, mY, qx, qy, len(cols_t)))
                elif ok_cnt == len(cols_t):
                    ext_xright["ALL_extend"] += 1
                else:
                    ext_xright["SOME_extend"] += 1
                    if len(ex_some_xright) < 4:
                        ex_some_xright.append((mX, mY, qx, qy, ok_cnt, len(cols_t)))

                # Reverse restriction on X[:-1]
                cols_full = _all_canonical_4colorings(mX, mY, M)
                rev_ok = sum(1 for Xc, Yc in cols_full if _unequal_mbits_from_words(Xc[:-1], Yc) == Mt)
                rev_xright["ALL" if rev_ok == len(cols_full) else ("NONE" if rev_ok == 0 else "SOME")] += 1

                # Check all 4 endpoint deletions
                outcomes4 = []
                for md in ("X[:-1]", "X[1:]", "Y[:-1]", "Y[1:]"):
                    if md == "X[:-1]":
                        oc, tot = ok_cnt, len(cols_t)
                    else:
                        _, c_md, oc, _ = test_one_deletion(X, Y, M, md)
                        tot = len(c_md)
                    outcomes4.append(("ALL" if oc == tot else ("NONE" if oc == 0 else "SOME"), oc, tot))
                if any(o[0] == "ALL" for o in outcomes4):
                    any4_stats["at_least_one_end_ALL"] += 1
                elif any(o[0] == "SOME" for o in outcomes4):
                    any4_stats["no_end_ALL_some_end_SOME"] += 1
                else:
                    any4_stats["ALL_4_ends_NO_extend!!"] += 1
                    ex_no_all4.append((mX, mY, qx, qy, outcomes4))

    print(f"  Completed in {time.monotonic()-t0:.2f}s | unbordered-diagonal cores={total_unb}")
    print(f"  Does X[:-1] stay unbordered?: {dict(trunc_bordered)}")
    print(f"  Partition comparison (X[:-1]): {dict(part_xright)}")
    print(f"  Forward 1-char 4-col extension (X[:-1] -> X): {dict(ext_xright)}")
    print(f"  Reverse truncation (M -> M(X[:-1], Y)): {dict(rev_xright)}")
    print(f"  Best among 4 endpoint deletions (X[:-1], X[1:], Y[:-1], Y[1:]): {dict(any4_stats)}")
    if ex_part_distort:
        print(f"  Sample partition distortions: {ex_part_distort}")
    if ex_no_xright:
        print(f"  Sample NO_extend on X[:-1]: {ex_no_xright}")
    if ex_some_xright:
        print(f"  Sample SOME_extend on X[:-1]: {ex_some_xright}")
    if ex_no_all4:
        print(f"  Sample ALL_4_ends_NO_extend: {ex_no_all4}")


def _run_unbordered_sat(mX: int, mY: int, query: str, timeout_s: float = 15.0):
    t0 = time.monotonic()
    if query == "XY+YX>=3":
        # Reuse run_r3 encoder idea but fix XX_{>0}=0 and YY_{>0}=0
        base = encode_unequal_g2_base(mX, mY, min_size=3)
    elif query == "3core":
        base = encode_unequal_g2_base(mX, mY, min_size=4)
    elif query == "M2_deg3":
        base = encode_unequal_g2_base(mX, mY, min_size=4)
    else:
        raise ValueError(query)

    cnf, vp, b_var, inS, N = base["cnf"], base["vpool"], base["b_var"], base["inS"], base["N"]
    # Force unbordered-diagonal: XX_{>0} = 0 and YY_{>0} = 0
    for s in range(1, mX):
        cnf.append([-b_var(0, s)])
    for s in range(1, mY):
        cnf.append([-b_var(3, s)])

    if query == "3core":
        add_min_deg_guard(base, inS, k=3, tag="uc3")
    elif query == "M2_deg3":
        D_max, ge_dist = add_unequal_comp_dist_vars(base)
        pickV = [vp.id(("pickV", r)) for r in range(N)]
        cnf.append(pickV)
        for r in range(N):
            cnf.append([-pickV[r], inS(r)])
            for r2 in range(r + 1, N):
                cnf.append([-pickV[r], -pickV[r2]])
        for d in range(1, D_max + 1):
            for r1 in range(N):
                for r2 in range(N):
                    if r1 != r2:
                        cnf.append([-pickV[r1], -inS(r2), -ge_dist[r2][d], ge_dist[r1][d]])
        add_min_deg_guard(base, lambda r: pickV[r], k=3, tag="um3")
    else:  # XY+YX>=3
        from pysat.card import CardEnc, EncType
        D_max, ge_dist = add_unequal_comp_dist_vars(base)
        pickV = [vp.id(("pickV", r)) for r in range(N)]
        cnf.append(pickV)
        for r in range(N):
            cnf.append([-pickV[r], inS(r)])
            for r2 in range(r + 1, N):
                cnf.append([-pickV[r], -pickV[r2]])
        for d in range(1, D_max + 1):
            for r1 in range(N):
                for r2 in range(N):
                    if r1 != r2:
                        cnf.append([-pickV[r1], -inS(r2), -ge_dist[r2][d], ge_dist[r1][d]])
        nbrE = add_unequal_per_entry_g2_to_vstar(base, pickV)
        u_lits = []
        for r in range(N):
            uv = vp.id(("uvxy", r))
            cnf.append([-nbrE[(1, r)], uv])
            cnf.append([-nbrE[(2, r)], uv])
            cnf.append([-uv, nbrE[(1, r)], nbrE[(2, r)]])
            u_lits.append(uv)
        cnf.extend(CardEnc.atleast(u_lits, bound=3, vpool=vp, encoding=EncType.seqcounter))

    res, raw_mdl = solve_cadical_with_timeout(cnf.clauses, timeout_s=timeout_s)
    dt = time.monotonic() - t0
    info = ""
    if res is True and raw_mdl is not None:
        mdl = set(raw_mdl)
        M_bits = extract_mbits(base, mdl)
        assert not any(M_bits[(0, s)] for s in range(1, mX))
        assert not any(M_bits[(3, s)] for s in range(1, mY))
        fv = [r for r in range(N) if query != "3core" and vp.id(("pickV", r)) in mdl]
        info = format_unequal_witness(mX, mY, M_bits, focus_v=(fv[0] if fv else None))
    return ("SAT" if res is True else ("UNSAT" if res is False else "TIMEOUT"), dt, info)


def experiment_3_unbordered_core_hardness() -> None:
    print("\n=== Experiment 3: Hardness of Unbordered-Diagonal Cores (XX_{>0} = YY_{>0} = 0) ===", flush=True)
    # 1. Check extremal G2 / q_min=4 families
    extremal = [
        ("m=4 q=4 K4 (abcb / bcbd)", "abcb", "bcbd"),
        ("(5,3) q=4 K4 (abcbd / bcb)", "abcbd", "bcb"),
        ("Zimin k=2 K5-e (8,8)", "abcbebcb", "bcbebcbd"),
        ("Zimin k=3 (16,16)", "abcbebcbfbcbebcb", "bcbebcbfbcbebcbd"),
    ]
    for name, Xs, Ys in extremal:
        X = tuple(ord(c) for c in Xs)
        Y = tuple(ord(c) for c in Ys)
        M = _unequal_mbits_from_words(X, Y)
        pX, pY = _min_period(X), _min_period(Y)
        _, _, _, adj, mds, _, _ = analyze_unequal_matrix_pure_python(len(X), len(Y), M)
        # Check Move 2 X[:-1] -> X 1-char 4-col extendability for small ones (len <= 8)
        ext_msg = ""
        if len(X) <= 8:
            Mt = _unequal_mbits_from_words(X[:-1], Y)
            cols_t = _all_canonical_4colorings(len(X) - 1, len(Y), Mt)
            ok = sum(1 for Xtc, Ytc in cols_t if any(_unequal_mbits_from_words(Xtc + (c,), Ytc) == M for c in range(4)))
            ext_msg = f" | X[:-1]->X ext={ok}/{len(cols_t)}"
        print(f"  {name}: min_period=({pX}/{len(X)}, {pY}/{len(Y)}), classes={len(adj)}, edges={sum(len(v) for v in adj.values())//2}{ext_msg}")

    # 2. SAT probes on unbordered-diagonal rectangular shapes
    print("  SAT probes restricted to unbordered-diagonal cores (XX_{>0}=0, YY_{>0}=0):")
    for mX, mY in [(6, 4), (7, 4), (7, 5), (8, 5), (9, 5)]:
        s_3c, d1, i1 = _run_unbordered_sat(mX, mY, "3core")
        s_m2, d2, i2 = _run_unbordered_sat(mX, mY, "M2_deg3")
        s_xy, d3, i3 = _run_unbordered_sat(mX, mY, "XY+YX>=3")
        print(f"    ({mX},{mY}) | 3-core: {s_3c:5s}({d1:.2f}s) | M2_deg3: {s_m2:5s}({d2:.2f}s) | XY+YX>=3: {s_xy:5s}({d3:.2f}s)")
        for lbl, st, inf in [("3core", s_3c, i1), ("M2_deg3", s_m2, i2), ("XY+YX>=3", s_xy, i3)]:
            if st == "SAT":
                print(f"      [{lbl}] {inf}")


def main() -> None:
    experiment_1_period_peeling()
    experiment_2_single_char_peeling()
    experiment_3_unbordered_core_hardness()


if __name__ == "__main__":
    main()
