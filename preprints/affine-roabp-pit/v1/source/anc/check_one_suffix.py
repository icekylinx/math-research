from itertools import combinations, product
from functools import lru_cache

import sympy as sp


def field_span(vectors, p, width):
    span = {(0,) * width}
    for vector in vectors:
        if vector not in span:
            span = {
                tuple((a + k * b) % p for a, b in zip(old, vector))
                for old in span
                for k in range(p)
            }
    return span


def exhaustive_dual_numbers():
    monomials = [[m for m in range(8) if value & (1 << m)] for value in range(256)]
    monomial_products = [
        [1 << (m | n) if not m & n else 0 for n in range(8)]
        for m in range(8)
    ]
    multiplication = []
    for left in monomials:
        row = []
        for right in monomials:
            value = 0
            for m in left:
                for n in right:
                    value ^= monomial_products[m][n]
            row.append(value)
        multiplication.append(row)

    def row_apply(row, matrix):
        a, b = row
        x, y, z, w = matrix
        return (
            multiplication[a][x] ^ multiplication[b][z],
            multiplication[a][y] ^ multiplication[b][w],
        )

    def mat_mul(left, right):
        return row_apply(left[:2], right) + row_apply(left[2:], right)

    def word_apply(factors):
        result = (1, 0, 0, 1)
        for factor in factors:
            result = mat_mul(result, factor)
        return result

    def coefficients(rows, budget=3):
        return [
            tuple((entry >> m) & 1 for entry in row)
            for row in rows
            for m in range(8)
            if m.bit_count() <= budget
        ]

    def span(rows, budget=3):
        return field_span(coefficients(rows, budget), 2, 2)

    locals_by_constant = []
    for i in range(3):
        variable = 1 << (1 << i)
        locals_by_constant.append([
            [
                (1 ^ a * variable, b * variable, c * variable, q ^ d * variable)
                for a, b, c, d in product((0, 1), repeat=4)
            ]
            for q in (0, 1)
        ])

    words = 0
    tested_starts = 0
    nontrivial_passive = 0
    earlier_passive = 0
    for constants in product((0, 1), repeat=3):
        zero_positions = [i for i, q in enumerate(constants) if q == 0]
        if not zero_positions:
            continue
        c = max(zero_positions)
        for factors in product(*(locals_by_constant[i][q] for i, q in enumerate(constants))):
            intervals = {
                (i, j): word_apply(factors[i:j])
                for i in range(3)
                for j in range(i + 1, 4)
            }
            if any(
                multiplication[m[0]][m[3]] ^ multiplication[m[1]][m[2]]
                for (i, j), m in intervals.items()
                if 0 in constants[i:j]
            ):
                continue
            words += 1
            prefix = word_apply(factors[:c])
            suffix = intervals[c, 3]
            proper_suffix = word_apply(factors[c + 1:])
            full = intervals[0, 3]
            constant_prefix = tuple(entry & 1 for entry in prefix)
            for initial_bp, initial_passive in product((0, 1), repeat=2):
                active = (1, initial_bp)
                initial = [active] + ([(0, 1)] if initial_passive else [])
                reachable = span(row_apply(s, prefix) for s in initial)
                lift = row_apply(active, constant_prefix)
                original = [row_apply(s, full) for s in initial]
                restarted = row_apply(lift, suffix)
                r_inverse = restarted[0]
                assert r_inverse & 1
                assert multiplication[r_inverse][restarted[0]] == 1
                for s in reachable:
                    response = row_apply(s, suffix)
                    multiplier = multiplication[response[0]][r_inverse]
                    assert response == tuple(multiplication[multiplier][entry] for entry in restarted)
                    if s == (0, 1) and multiplier not in (0, 1):
                        nontrivial_passive += 1
                        earlier_passive += c > 0
                assert span(original) == span([restarted])

                local = row_apply(lift, factors[c])
                next_lift = tuple(entry & 1 for entry in local)
                kernel = [s for s in span([local]) if s[0] == 0]
                assert all(s in span([local], 1) for s in kernel)
                next_active = row_apply(next_lift, proper_suffix)
                next_passive = [row_apply(s, proper_suffix) for s in kernel]
                new_witnesses = coefficients([next_active], 1) + coefficients(next_passive, 0)
                old_witnesses = coefficients(original[:1], 1) + coefficients(original[1:], 0)
                assert field_span(new_witnesses, 2, 2) == field_span(old_witnesses, 2, 2) == span(original)
                tested_starts += 1
    print(f"GF(2), three dual-number blocks, width 2: {words} rank-preserving zero-suffix words, "
          f"{tested_starts} weighted starts, {nontrivial_passive} nonconstant passive-row multipliers "
          f"of which {earlier_passive} have a nonempty prefix before the restart.")


def trinilpotent_example():
    p = 3
    x1, x2, x3, x4 = variables = sp.symbols("x1 x2 x3 x4")

    @lru_cache(None)
    def reduce(polynomial):
        return sum(
            coefficient * sp.prod(x**exponent for x, exponent in zip(variables, exponents))
            for exponents, coefficient in sp.Poly(polynomial, *variables, modulus=p).terms()
            if max(exponents) < 3
        )

    def mat_mul(left, right):
        return (left * right).applyfunc(reduce)

    def word_apply(factors):
        result = sp.eye(3)
        for factor in factors:
            result = mat_mul(result, factor)
        return result

    def coefficients(row, budget=4):
        coefficients_by_column = [
            dict(sp.Poly(entry, *variables, modulus=p).terms()) for entry in row
        ]
        return [
            tuple(int(column.get(exponents, 0)) % p for column in coefficients_by_column)
            for exponents in set().union(*coefficients_by_column)
            if sum(exponent != 0 for exponent in exponents) <= budget
        ]

    def span(rows, budget=4):
        return field_span(
            [vector for row in rows for vector in coefficients(row, budget)], p, 3
        )

    def lower(e, b0, b1, q0, q1):
        return sp.Matrix([[e, 0, 0], [b0, q0, 0], [b1, 0, q1]])

    def upper(c0, c1):
        return sp.Matrix([[1, c0, c1], [0, 1, 0], [0, 0, 1]])

    factors = [
        lower(1 + x1 + x1**2, 2*x1, x1**2, 1, 1),
        lower(1 + x2, x2, x2**2, 0, 1 + x2),
        mat_mul(lower(1 + x3, x3**2, x3, 1, 0), upper(x3, x3**2)),
        mat_mul(lower(1 + x4, x4, x4**2, 1, 1), upper(x4**2, x4)),
    ]
    zero = dict.fromkeys(variables, 0)
    intervals = {
        (i, j): word_apply(factors[i:j])
        for i in range(4)
        for j in range(i + 1, 5)
    }
    for interval in intervals.values():
        rank = interval.subs(zero).rank()
        for rows in combinations(range(3), rank + 1):
            for cols in combinations(range(3), rank + 1):
                assert reduce(interval.extract(rows, cols).det()) == 0

    c = 1
    passive_ranks = [intervals[i, 4].subs(zero)[1:, 1:].rank() for i in range(4)]
    assert passive_ranks == [0, 0, 1, 2]
    active = sp.Matrix([[1, 0, 1]])
    passive_basis = [sp.Matrix([[0, 1, 0]]), sp.Matrix([[0, 0, 1]])]
    initial = [active, *passive_basis]
    original = [mat_mul(row, intervals[0, 4]) for row in initial]
    prefix_space = span([mat_mul(row, intervals[0, c]) for row in initial])
    lift = mat_mul(active, intervals[0, c].subs(zero))
    suffix = intervals[c, 4]
    restarted = mat_mul(lift, suffix)
    r = restarted[0]
    assert r.subs(zero) == 1
    for s in prefix_space:
        response = mat_mul(sp.Matrix([s]), suffix)
        assert (response*r - restarted*response[0]).applyfunc(reduce) == sp.zeros(1, 3)
    assert span(original) == span([restarted])

    local = mat_mul(lift, factors[c])
    next_lift = local.subs(zero)
    kernel = [s for s in span([local]) if s[0] == 0]
    assert set(kernel) == {(0, 0, j) for j in range(p)}
    proper_suffix = intervals[c + 1, 4]
    new_witnesses = coefficients(mat_mul(next_lift, proper_suffix), 3)
    for s in kernel:
        new_witnesses += coefficients(mat_mul(sp.Matrix([s]), proper_suffix), 2)
    old_witnesses = coefficients(original[0], 3)
    for response in original[1:]:
        old_witnesses += coefficients(response, 2)
    assert field_span(new_witnesses, p, 3) == field_span(old_witnesses, p, 3) == span(original)
    passive = passive_basis[1]
    assert tuple(passive) in prefix_space
    response = mat_mul(passive, suffix)
    special = {x2: 0, x4: 0}
    assert reduce(response[0].subs(special) - (x3 + x3**2)*r.subs(special)) == 0
    assert reduce(x3**2) != 0 and reduce(x3**3) == 0
    print("GF(3), four cubic-nilpotent blocks, width 3: all 10 intervals checked, "
          f"all {len(prefix_space)} vectors at the earlier cut checked, restart passive kernel dimension 1, "
          "pure passive multiplier restricts to x3 + x3^2 in the block after the restart.")


if __name__ == "__main__":
    exhaustive_dual_numbers()
    trinilpotent_example()
