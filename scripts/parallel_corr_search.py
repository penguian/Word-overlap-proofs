#!/usr/bin/env python3
"""Parallel correlation-class search sharded by Restricted Growth String prefixes."""

from __future__ import annotations

import argparse
import os
from multiprocessing import Pool


def overlap_match(u: tuple[int, ...], v: tuple[int, ...], s: int) -> bool:
    m = len(u)
    return all(u[s + j] == v[j] for j in range(m - s))


def corr_matrix(x: tuple[int, ...], y: tuple[int, ...]) -> tuple[tuple[bool, ...], ...]:
    m = len(x)
    return (
        tuple(overlap_match(x, x, s) for s in range(m)),
        tuple(overlap_match(x, y, s) for s in range(m)),
        tuple(overlap_match(y, x, s) for s in range(m)),
        tuple(overlap_match(y, y, s) for s in range(m)),
    )


def canonical_class(mat: tuple[tuple[bool, ...], ...]) -> tuple[tuple[bool, ...], ...]:
    xx, xy, yx, yy = mat
    return min(
        (xx, xy, yx, yy),
        (xx, yx, xy, yy),
        (yy, yx, xy, xx),
        (yy, xy, yx, xx),
    )


def g2_degeneracy(mat: tuple[tuple[bool, ...], ...]) -> int:
    """Compute the degeneracy of the forced conflict graph G_2(M) of H(M)."""
    m = len(mat[0])
    parent = list(range(2 * m))

    def find(a: int) -> int:
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a

    def union(a: int, b: int) -> None:
        ra, rb = find(a), find(b)
        if ra != rb:
            parent[ra] = rb

    offs = [(0, 0), (0, m), (m, 0), (m, m)]
    zero_shifts = []
    for e_idx, (off_u, off_v) in enumerate(offs):
        for s in range(m):
            if mat[e_idx][s]:
                for j in range(m - s):
                    union(off_u + s + j, off_v + j)
            else:
                zero_shifts.append((off_u, off_v, s))

    roots = set(find(p) for p in range(2 * m))
    adj: dict[int, set[int]] = {r: set() for r in roots}
    for off_u, off_v, s in zero_shifts:
        pairs = set()
        for j in range(m - s):
            a, b = find(off_u + s + j), find(off_v + j)
            if a != b:
                pairs.add((a, b) if a < b else (b, a))
        if len(pairs) == 1:
            u, v = next(iter(pairs))
            adj[u].add(v)
            adj[v].add(u)

    rem = set(roots)
    degen = 0
    while rem:
        v = min(rem, key=lambda u: len(adj[u] & rem))
        deg = len(adj[v] & rem)
        if deg > degen:
            degen = deg
        rem.remove(v)
    return degen


def _rgs_prefixes(total_len: int, q: int, prefix_len: int) -> list[tuple[list[int], int]]:
    """Generate all RGS prefixes of length `prefix_len` along with `max_sym`."""
    prefixes: list[tuple[list[int], int]] = []
    cur: list[int] = []

    def rec(pos: int, max_sym: int) -> None:
        if pos == prefix_len:
            prefixes.append((cur.copy(), max_sym))
            return
        limit = min(max_sym + 1, q)
        for s in range(limit):
            cur.append(s)
            rec(pos + 1, max(max_sym, s + 1))
            cur.pop()

    rec(0, 0)
    return prefixes


def _search_rgs_shard(
    args: tuple[int, int, list[int], int]
) -> dict[tuple[tuple[bool, ...], ...], tuple[tuple[int, ...], tuple[int, ...]]]:
    m, q, prefix, init_max_sym = args
    total_len = 2 * m
    cur = prefix + [0] * (total_len - len(prefix))
    local: dict[tuple[tuple[bool, ...], ...], tuple[tuple[int, ...], tuple[int, ...]]] = {}

    def rec(pos: int, max_sym: int) -> None:
        if pos == total_len:
            x = tuple(cur[:m])
            y = tuple(cur[m:])
            if x != y:
                key = canonical_class(corr_matrix(x, y))
                if key not in local:
                    local[key] = (x, y)
            return
        limit = min(max_sym + 1, q)
        for s in range(limit):
            cur[pos] = s
            rec(pos + 1, max(max_sym, s + 1))

    rec(len(prefix), init_max_sym)
    return local


def search_parallel(
    m: int, q: int, workers: int | None = None
) -> dict[tuple[tuple[bool, ...], ...], tuple[tuple[int, ...], tuple[int, ...]]]:
    """Enumerate all canonical correlation classes for (m, q) using RGS sharding."""
    if m < 1 or q < 1:
        raise ValueError("m and q must be positive integers")

    prefix_len = min(2 * m, 4)
    shards = [
        (m, q, prefix, max_sym)
        for prefix, max_sym in _rgs_prefixes(2 * m, q, prefix_len)
    ]
    n_workers = workers or (os.cpu_count() or 1)
    merged: dict[tuple[tuple[bool, ...], ...], tuple[tuple[int, ...], tuple[int, ...]]] = {}

    if n_workers == 1 or len(shards) <= 1:
        for shard in shards:
            for k, v in _search_rgs_shard(shard).items():
                if k not in merged:
                    merged[k] = v
        return merged

    with Pool(processes=n_workers) as pool:
        for partial in pool.imap_unordered(_search_rgs_shard, shards):
            for k, v in partial.items():
                if k not in merged:
                    merged[k] = v
    return merged


def fmt_mat(mat: tuple[tuple[bool, ...], ...]) -> list[str]:
    return ["".join("1" if b else "0" for b in row) for row in mat]


def check_oeis(workers: int | None = None) -> None:
    expected = {1: 1, 2: 6, 3: 20, 4: 55, 5: 141}
    for m, exp in expected.items():
        got = len(search_parallel(m=m, q=4, workers=workers))
        assert got == exp, f"OEIS A152959 mismatch at m={m}: got {got}, expected {exp}"
        print(f"OK: b({m}, 4) = {got} (matches OEIS A152959)")


def main() -> None:
    parser = argparse.ArgumentParser(
        description="RGS-sharded parallel word-pair correlation search."
    )
    parser.add_argument("-m", type=int, default=4, help="Word length (default: 4)")
    parser.add_argument("-q", type=int, default=4, help="Alphabet size (default: 4)")
    parser.add_argument("-w", "--workers", type=int, default=None, help="Worker processes")
    parser.add_argument(
        "--check-oeis",
        action="store_true",
        help="Verify m = 1..5 against OEIS A152959 ([1, 6, 20, 55, 141])",
    )
    parser.add_argument(
        "--diff",
        action="store_true",
        help="Extract classes in B(m, q) \\ B(m, q - 1)",
    )
    parser.add_argument(
        "--check-g2",
        action="store_true",
        help="Compute maximum G_2(M) degeneracy over all found classes",
    )
    args = parser.parse_args()

    if args.check_oeis:
        check_oeis(workers=args.workers)
        return

    classes = search_parallel(m=args.m, q=args.q, workers=args.workers)
    print(f"m={args.m}, q={args.q}: found {len(classes)} canonical classes")

    if args.diff and args.q >= 2:
        prev = search_parallel(m=args.m, q=args.q - 1, workers=args.workers)
        diff_keys = sorted(set(classes.keys()) - set(prev.keys()))
        print(f"B({args.m}, {args.q}) \\ B({args.m}, {args.q - 1}): {len(diff_keys)} classes")
        for key in diff_keys:
            x, y = classes[key]
            print(f"  X={x}, Y={y}, M={fmt_mat(key)}")

    if args.check_g2:
        max_degen = max((g2_degeneracy(key) for key in classes), default=0)
        print(f"Max G_2(M) degeneracy for m={args.m}, q={args.q}: {max_degen}")


if __name__ == "__main__":
    main()
