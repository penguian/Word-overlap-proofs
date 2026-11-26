#!/usr/bin/env python3
"""
Phase 1, Test 1: Single-word G_2(v) and H(v) exhaustive check for m = 2..16.

By `SingleWord.autocorr_q2_saturation`, every realizable single-word
autocorrelation over any alphabet size q is realized by a binary word
starting with 0 (2^{m-1} words). For every unique autocorrelation vector v, checks:
  1. Max degeneracy of G_2(v) (is G_2(v) always a forest, 1-degenerate?)
  2. 1-word M2_strong: max_C |{N in N_{G2}(C) : minDist(N) <= minDist(C)}|
  3. Reverse-M2 greedy 2-colouring of H(v) along increasing minDist
"""

import time


def analyze_length(m: int):
    t0 = time.monotonic()
    seen_ac: set[int] = set()
    max_degen = 0
    max_m2_deg = 0
    greedy_fails = 0
    degen_ex = None
    m2_ex = None
    greedy_ex = None

    # Words of length m over {0, 1} starting with 0
    half = 1 << (m - 1)
    masks = [((1 << (m - s)) - 1) for s in range(m)]

    for w in range(half):
        # Compute autocorrelation bitmask: bit s is 1 iff (w & mask[s]) == ((w >> s) & mask[s])
        ac = 1  # s = 0 is always 1
        for s in range(1, m):
            ms = masks[s]
            if (w & ms) == ((w >> s) & ms):
                ac |= 1 << s
        if ac in seen_ac:
            continue
        seen_ac.add(ac)

        # 1-bit union-find components
        par = list(range(m))

        def find(x: int) -> int:
            while par[x] != x:
                par[x] = par[par[x]]
                x = par[x]
            return x

        for s in range(1, m):
            if (ac >> s) & 1:
                for j in range(m - s):
                    ra, rb = find(s + j), find(j)
                    if ra != rb:
                        if ra < rb:
                            par[rb] = ra
                        else:
                            par[ra] = rb

        r2id = {}
        comp_of = [0] * m
        nc = 0
        for i in range(m):
            r = find(i)
            cid = r2id.get(r)
            if cid is None:
                cid = nc
                r2id[r] = nc
                nc += 1
            comp_of[i] = cid

        min_dist = [m] * nc
        for i in range(m):
            d = i if i < m - 1 - i else m - 1 - i
            c = comp_of[i]
            if d < min_dist[c]:
                min_dist[c] = d

        adj = [0] * nc
        clauses = []
        for s in range(1, m):
            if not ((ac >> s) & 1):
                pairs = set()
                for j in range(m - s):
                    cu, cv = comp_of[s + j], comp_of[j]
                    if cu != cv:
                        pairs.add((cu, cv) if cu < cv else (cv, cu))
                if len(pairs) == 1:
                    a, b = next(iter(pairs))
                    adj[a] |= 1 << b
                    adj[b] |= 1 << a
                clauses.append(sorted(pairs))

        # Degeneracy of G_2(v)
        rem = (1 << nc) - 1
        degen = 0
        while rem:
            best_d = m + 1
            best_v = -1
            tmp = rem
            while tmp:
                lsb = tmp & -tmp
                v = lsb.bit_length() - 1
                tmp ^= lsb
                d = (adj[v] & rem).bit_count()
                if d < best_d:
                    best_d = d
                    best_v = v
                    if d == 0:
                        break
            if best_d > degen:
                degen = best_d
            rem ^= 1 << best_v

        if degen > max_degen:
            max_degen = degen
            degen_ex = (f"{w:0{m}b}", bin(ac)[2:].zfill(m)[::-1], nc, degen)

        # 1-word M2_strong degree
        for v in range(nc):
            dv = min_dist[v]
            cnt = 0
            mask = adj[v]
            while mask:
                lsb = mask & -mask
                u = lsb.bit_length() - 1
                mask ^= lsb
                if min_dist[u] <= dv:
                    cnt += 1
            if cnt > max_m2_deg:
                max_m2_deg = cnt
                m2_ex = (f"{w:0{m}b}", bin(ac)[2:].zfill(m)[::-1], nc, cnt, dv)

        # Reverse-M2 greedy 2-colouring
        order = sorted(range(nc), key=lambda c: (min_dist[c], -adj[c].bit_count(), c))
        col = [-1] * nc
        ok_greedy = True
        for v in order:
            # Try colour 0 then 1
            chosen = -1
            for c_try in (0, 1):
                col[v] = c_try
                valid = True
                for cl in clauses:
                    has_uncol = False
                    sat = False
                    for a, b in cl:
                        ca, cb = col[a], col[b]
                        if ca >= 0 and cb >= 0:
                            if ca != cb:
                                sat = True
                                break
                        else:
                            has_uncol = True
                    if not sat and not has_uncol:
                        valid = False
                        break
                if valid:
                    chosen = c_try
                    break
                col[v] = -1
            if chosen < 0:
                ok_greedy = False
                break
        if not ok_greedy:
            greedy_fails += 1
            if greedy_ex is None:
                greedy_ex = (f"{w:0{m}b}", bin(ac)[2:].zfill(m)[::-1], nc)

    dt = time.monotonic() - t0
    return len(seen_ac), max_degen, max_m2_deg, greedy_fails, dt, degen_ex, m2_ex, greedy_ex


def main() -> None:
    print("Stage 1 Test 1: Exhaustive single-word G_2(v) & H(v) check (all q via Fin 2)", flush=True)
    for m in range(2, 17):
        n_ac, md, mm2, gf, dt, dex, mex, gex = analyze_length(m)
        print(
            f"m={m:2d}: uniq_ac={n_ac:5d} | max_degen={md} | max_M2_deg={mm2} | greedy2_fails={gf:4d} ({dt:5.2f}s)",
            flush=True,
        )
        if md >= 2 and dex:
            print(f"   degen>=2 ex: w={dex[0]} ac={dex[1]} comps={dex[2]} degen={dex[3]}")
        if mm2 >= 2 and mex:
            print(f"   M2>=2 ex:    w={mex[0]} ac={mex[1]} comps={mex[2]} deg={mex[3]} at d*={mex[4]}")
        if gf > 0 and gex:
            print(f"   greedy2 ex:  w={gex[0]} ac={gex[1]} comps={gex[2]}")


if __name__ == "__main__":
    main()
