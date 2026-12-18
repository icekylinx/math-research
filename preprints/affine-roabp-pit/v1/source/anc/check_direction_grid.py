"""Finite checks of interval pruning and digit polarization, using only stdlib."""

from itertools import product
from math import comb


def check_intervals():
    for n in range(1, 4):
        # Physical factors have positions 1 through n, with endpoints 0 and n+1.
        intervals = [(a, b) for a in range(n + 2) for b in range(a, n + 2)]
        covered = {
            (a, b): {(c, d) for c, d in intervals if a <= c <= d <= b}
            for a, b in intervals
        }
        active = {
            (a, b) for a, b in intervals if min(b, n) - max(a, 1) >= 1
        }
        largest = 0
        for mask in range(1 << len(intervals)):
            remaining = {interval for i, interval in enumerate(intervals)
                         if mask & (1 << i)} & active
            retained = {
                interval for interval in remaining
                if not any(interval in covered[outer] - {outer} for outer in remaining)
            }
            assert len({a for a, _ in retained}) == len(retained) <= n
            assert remaining <= set().union(*(covered[outer] for outer in retained))
            largest = max(largest, len(retained))
        assert largest == (n if n >= 2 else 0)
        print(f"n={n}: {1 << len(intervals):,} interval families, largest retained {largest}")


def mul(a, b):
    """Multiply in GF(8), encoded modulo x^3 + x + 1."""
    value = 0
    while b:
        if b & 1:
            value ^= a
        a <<= 1
        if a & 8:
            a ^= 0b1011
        b >>= 1
    return value


def power(a, exponent):
    value = 1
    while exponent:
        if exponent & 1:
            value = mul(value, a)
        a = mul(a, a)
        exponent >>= 1
    return value


def lagrange(y):
    values = []
    for i in range(3):
        numerator = denominator = 1
        for j in range(3):
            if i != j:
                numerator = mul(numerator, y ^ j)
                denominator = mul(denominator, i ^ j)
        values.append(mul(numerator, power(denominator, 6)))
    return tuple(values)


def odd_splits(total, target):
    """Ordinary multinomial allocations of total to amplitudes, retaining odd terms."""
    for split in product(*(range(min(total, cap) + 1) for cap in target)):
        if sum(split) != total:
            continue
        ways = 1
        remaining = total
        for amount in split:
            ways *= comb(remaining, amount)
            remaining -= amount
        if ways % 2:
            yield split


def extract(poly, target):
    """Extract the amplitude coefficient by ordinary multinomials, not digit copies."""
    coefficient = {}
    for alpha, value in poly.items():
        for allocations in product(*(odd_splits(a, target) for a in alpha)):
            direction_exponents = tuple(zip(*allocations))
            if tuple(map(sum, direction_exponents)) == target:
                coefficient[direction_exponents] = coefficient.get(direction_exponents, 0) ^ value
    return {exponents: value for exponents, value in coefficient.items() if value}


def copies(alpha):
    return tuple(1 << j for a in alpha for j in range(a.bit_length()) if a & (1 << j))


def check_tensor(poly):
    alpha = max(poly, key=lambda term: len(copies(term)))
    target = copies(alpha)
    tensor = extract(poly, target)
    assert tensor
    for exponents in tensor:
        assert all(row.count(q) == 1 and row.count(0) == len(row) - 1
                   for row, q in zip(exponents, target))
    assert any(tuple(map(sum, zip(*exponents))) == alpha and coefficient == poly[alpha]
               for exponents, coefficient in tensor.items())
    return target, tensor


def evaluate(tensor, directions):
    basis = tuple(map(lagrange, directions))
    value = 0
    for exponents, coefficient in tensor.items():
        term = coefficient
        for row, vector in zip(exponents, basis):
            for exponent, coordinate in zip(row, vector):
                if exponent:
                    term = mul(term, power(coordinate, exponent))
        value ^= term
    return value


def check_polarization():
    exhaustive = 0
    for degree in range(1, 4):
        monomials = [alpha for alpha in product(range(degree + 1), repeat=3)
                     if sum(alpha) == degree]
        for mask in range(1, 1 << len(monomials)):
            check_tensor({alpha: 1 for i, alpha in enumerate(monomials) if mask & (1 << i)})
            exhaustive += 1
    print(f"{exhaustive:,} nonzero homogeneous GF(2) polynomials checked by formal extraction")

    lower_weight_example = {(4, 0, 0): 1, (0, 3, 1): 3}
    cases = [
        {(4, 0, 0): 1},
        lower_weight_example,
        {(5, 2, 0): 5, (0, 3, 4): 7, (0, 0, 7): 6},
        {(3, 3, 0): 1, (0, 2, 4): 3, (0, 0, 6): 5},
        {(8, 0, 0): 5, (0, 4, 4): 2},
        {(16, 0, 0): 7},
        {(0, 8, 8): 1, (8, 0, 8): 5, (0, 0, 16): 3},
    ]
    tuples = prefixes = largest_bad = 0
    for poly in cases:
        target, tensor = check_tensor(poly)
        s = len(target)
        live = [set() for _ in range(s + 1)]
        for points in product(range(8), repeat=s):
            tuples += 1
            if evaluate(tensor, points):
                for depth in range(s + 1):
                    live[depth].add(points[:depth])
        assert live[0] == {()}
        for depth in range(s):
            for prefix in live[depth]:
                bad = sum(prefix + (y,) not in live[depth + 1] for y in range(8))
                assert bad <= 2
                largest_bad = max(largest_bad, bad)
                prefixes += 1
    assert largest_bad == 2
    assert extract(lower_weight_example, (4,)) == {((4, 0, 0),): 1, ((0, 3, 1),): 3}
    print(f"{len(cases)} GF(8) examples, {tuples:,} direction tuples, {prefixes:,} live prefixes; "
          f"maximum {largest_bad} bad values, and a low-weight tensor counterexample")


def check_union():
    bad_union = set()
    for a, b in ((0, 1), (2, 3), (4, 5)):
        # This is the fourth power of the interpolant (y-a)(y-b).
        poly = {tuple(4 if j == i else 0 for j in range(3)):
                power(mul(i ^ a, i ^ b), 4) for i in range(3)}
        _, tensor = check_tensor({alpha: value for alpha, value in poly.items() if value})
        bad = {y for y in range(8) if evaluate(tensor, (y,)) == 0}
        assert bad == {a, b}
        bad_union.update(bad)
    assert bad_union == set(range(6))
    assert all(set(range(8)) - {omitted} - bad_union for omitted in range(8))
    print("Three GF(8) tests forbid six distinct directions; all eight seven-element grids hit")


if __name__ == "__main__":
    check_intervals()
    check_polarization()
    check_union()
