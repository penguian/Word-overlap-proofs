#!/usr/bin/env python3
"""Cross-check OEIS A152139 / A152959 counts and extremal q = 4 witnesses."""

from __future__ import annotations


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


def count_classes(m: int, q: int) -> dict[tuple[tuple[bool, ...], ...], tuple[tuple[int, ...], tuple[int, ...]]]:
    """Enumerate correlation classes using restricted growth strings of length 2m."""
    classes: dict[tuple[tuple[bool, ...], ...], tuple[tuple[int, ...], tuple[int, ...]]] = {}
    cur = [0] * (2 * m)

    def gen(pos: int, max_sym: int) -> None:
        if pos == 2 * m:
            x = tuple(cur[:m])
            y = tuple(cur[m:])
            if x != y:
                key = canonical_class(corr_matrix(x, y))
                if key not in classes:
                    classes[key] = (x, y)
            return
        limit = min(max_sym + 1, q)
        for s in range(limit):
            cur[pos] = s
            gen(pos + 1, max(max_sym, s + 1))

    gen(0, 0)
    return classes


def is_k_colorable_constraint_system(mat: tuple[tuple[bool, ...], ...], k: int) -> bool:
    """Exact backtracking check for k-colourability of the 1-bit component mismatch constraint system H(M)."""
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

    roots = sorted({find(p) for p in range(2 * m)})
    r_idx = {r: i for i, r in enumerate(roots)}
    clauses = []
    for off_u, off_v, s in zero_shifts:
        pairs = set()
        for j in range(m - s):
            a, b = r_idx[find(off_u + s + j)], r_idx[find(off_v + j)]
            if a != b:
                pairs.add((a, b) if a < b else (b, a))
        if not pairs:
            return False
        clauses.append(list(pairs))

    diff_pairs = set()
    for i in range(m):
        a, b = r_idx[find(i)], r_idx[find(m + i)]
        if a != b:
            diff_pairs.add((a, b) if a < b else (b, a))
    clauses.append(list(diff_pairs))

    n = len(roots)
    col = [-1] * n

    def bt(i: int) -> bool:
        if i == n:
            return all(any(col[a] != col[b] for a, b in cl) for cl in clauses)
        max_c = 1 if i == 0 else k
        for c in range(max_c):
            col[i] = c
            if bt(i + 1):
                return True
        col[i] = -1
        return False

    return bt(0)


def fmt_mat(mat: tuple[tuple[bool, ...], ...]) -> list[str]:
    return ["".join("1" if b else "0" for row in [entry] for b in row) for entry in mat]


def main() -> None:
    expected_a152959 = {1: 1, 2: 6, 3: 20, 4: 55, 5: 141}
    for m, exp in expected_a152959.items():
        got4 = len(count_classes(m, 4))
        assert got4 == exp, f"m={m}: got {got4}, expected {exp}"
        if m <= 4:
            got5 = len(count_classes(m, 5))
            assert got5 == exp, f"m={m}, q=5: got {got5}, expected {exp}"
        print(f"OK: b({m}, 4) = {got4}")

    witnesses = [
        ("m=4 unique", (0, 1, 2, 1), (1, 2, 1, 3), ["1000", "0101", "0000", "1000"]),
        ("m=6 Class 1", (0, 1, 2, 1, 2, 1), (1, 2, 1, 2, 1, 3), ["100000", "010101", "000000", "100000"]),
        ("m=6 Class 2", (0, 1, 1, 2, 1, 1), (1, 1, 2, 1, 1, 3), ["100000", "010011", "000000", "100000"]),
        ("m=7 Class 1", (0, 1, 0, 0, 1, 0, 2), (3, 0, 1, 0, 0, 1, 0), ["1000000", "0000000", "0100101", "1000000"]),
        ("m=7 Class 2", (0, 0, 1, 0, 0, 2, 0), (0, 3, 0, 0, 1, 0, 0), ["1000001", "0000001", "0010011", "1000001"]),
    ]
    for name, x, y, expected_bits in witnesses:
        mat = corr_matrix(x, y)
        assert fmt_mat(mat) == expected_bits, f"{name}: got {fmt_mat(mat)}, expected {expected_bits}"
        assert not is_k_colorable_constraint_system(mat, 3), f"{name}: unexpectedly 3-colorable"
        assert is_k_colorable_constraint_system(mat, 4), f"{name}: unexpectedly not 4-colorable"
        print(f"OK: {name} verified (q=4 required, M={expected_bits})")

    # Verify the m = 9 K_5 counterexample to naive global symbol merging
    x_m9 = (0, 3, 0, 1, 2, 4, 3, 0, 1)
    y_m9 = (2, 4, 3, 0, 4, 3, 4, 2, 3)
    m9_mat = corr_matrix(x_m9, y_m9)
    for u in range(5):
        for v in range(u + 1, 5):
            mx = tuple(u if c == v else c for c in x_m9)
            my = tuple(u if c == v else c for c in y_m9)
            assert corr_matrix(mx, my) != m9_mat, f"m=9 K5 merge ({u}, {v}) unexpectedly preserved M"
    x_m9_q2 = (0, 0, 0, 1, 0, 1, 1, 1, 1)
    y_m9_q2 = (0, 0, 0, 0, 1, 1, 1, 0, 1)
    assert corr_matrix(x_m9_q2, y_m9_q2) == m9_mat, "m=9 K5 binary realization mismatch"
    print(f"OK: m=9 K5 refutation verified (all 10 global merges fail, q=2 witness matches M={fmt_mat(m9_mat)})")


if __name__ == "__main__":
    main()
