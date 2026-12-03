#!/usr/bin/env python3
"""Finite checks for translation and permutation marginals in every order."""

from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
from math import comb, prod

from check_degree import budget, digit_weight, linear, matrix_rank, multiply, sparse, substitute, translate


def subsets(n):
    return [tuple(i for i in range(n) if mask & (1 << i)) for mask in range(1 << n)]


def cut_rank(poly, left, p):
    right = tuple(i for i in range(len(next(iter(poly)))) if i not in left)
    project = lambda alpha, indices: tuple(alpha[i] for i in indices)
    entries = {(project(a, left), project(a, right)): c for a, c in poly.items()}
    rows = sorted({a for a, _ in entries})
    columns = sorted({b for _, b in entries})
    return matrix_rank([[entries.get((a, b), 0) for b in columns] for a in rows], p)


@cache
def binomial_choices(exponent, p):
    coefficients = [(i, comb(exponent, i)) for i in range(exponent + 1)]
    return [(i, c) for i, c in coefficients if not p or c % p]


def shift(poly, indices, p):
    """Expand H(Y+t*1_indices), with t recorded in the first exponent."""
    terms = []
    for alpha, c in poly.items():
        choices = [binomial_choices(e, p) if i in indices else [(0, 1)]
                   for i, e in enumerate(alpha)]
        for row in product(*choices):
            shifts, factors = zip(*row)
            exponents = (sum(shifts),) + tuple(e - j for e, j in zip(alpha, shifts))
            terms.append((exponents, c * prod(factors)))
    return sparse(terms, p)


def check_subsets(poly, p):
    n = len(next(iter(poly)))
    cuts = subsets(n)
    ranks = {left: cut_rank(poly, left, p) for left in cuts}
    shifted = {left: shift(poly, left, p) for left in cuts}
    for left in cuts:
        right = tuple(i for i in range(n) if i not in left)
        opposite = sparse(((a, (-1) ** a[0] * c) for a, c in shifted[right].items()), p)
        assert shifted[left] == opposite
        assert all(digit_weight(a[0], p) <= budget(ranks[left], p) for a in shifted[left])
    return ranks


def profile(alpha, p, layers):
    counts = tuple(sum(e // p ** i % p for e in alpha) for i in range(layers))
    return sum(counts), sum(alpha), counts[::-1]


def test_marginals(poly, ranks, p):
    """Extract the matched-power permutation polynomial and check its marginals."""
    width = max(ranks.values())
    b = budget(width, p)
    powers = [1]
    while powers[-1] <= max(max(a) for a in poly):
        powers.append(p * powers[-1])
    alpha = max(poly, key=lambda a: profile(a, p, len(powers)))
    bad_order = next(j for j in range(1, 2 * width) if digit_weight(j, p) > b)
    assert all(sum(bool(e // q % p) for e in alpha) < bad_order for q in powers)

    matched = {}
    for i, exponent in enumerate(alpha):
        for q in powers:
            if exponent // q % p and q not in matched.values():
                matched[i] = q
                break
    if not matched:
        return 0

    selected = tuple(matched)
    order = [e - matched.get(i, 0) for i, e in enumerate(alpha)]
    terms = []
    for exponent, coefficient in poly.items():
        residual = [x - y for x, y in zip(exponent, order)]
        if any(e < 0 or (e > 0) != (i in matched) for i, e in enumerate(residual)):
            continue
        factors = prod(comb(e, j) for e, j in zip(exponent, order))
        terms.append((tuple(residual[i] for i in selected), coefficient * factors))
    projected = sparse(terms, p)
    labels = tuple(matched.values())
    degree = max(map(sum, projected))
    top = {a: c for a, c in projected.items() if sum(a) == degree}
    assert labels in top and all(sorted(a) == sorted(labels) for a in top)

    groups_checked = 0
    for positions in combinations(range(len(selected)), b + 1):
        marginal = sparse(((tuple(x for i, x in enumerate(a) if i not in positions), c)
                           for a, c in top.items()), p)
        assert not marginal
        groups_checked += 1

    total_patterns = 0
    for left in subsets(len(selected)):
        patterns = {frozenset(a[i] for i in left) for a in top}
        assert len(patterns) <= cut_rank(top, left, p) <= ranks[tuple(selected[i] for i in left)]
        total_patterns += len(patterns)
    m = len(selected) // (b + 1)
    assert total_patterns * 2 ** m >= 2 ** len(selected) * 3 ** m
    return groups_checked


def exhaustive():
    count = mixed = cut_count = 0
    monomials = ((0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2))
    differences = [linear([-1, 1, 0]), linear([-1, 0, 1])]
    for p in (2, 3):
        images = [substitute({a: 1}, differences, 3, p) for a in monomials]
        for coefficients in product(range(p), repeat=len(monomials)):
            if not any(coefficients):
                continue
            poly = sparse(((a, coefficient * c) for coefficient, image in zip(coefficients, images)
                           for a, c in image.items()), p)
            ranks = check_subsets(poly, p)
            test_marginals(poly, ranks, p)
            count += 1
            cut_count += len(ranks)
            mixed += len({sum(a) for a in poly}) > 1
    print(f"Exhaustive: {count} invariant polynomials over GF(2)/GF(3), "
          f"{mixed} inhomogeneous, {cut_count:,} subset shifts")


def inhomogeneous_words():
    marginal_count = cut_count = words = 0
    for p, low, high in ((2, 1, 8), (2, 4, 64), (3, 1, 9), (3, 3, 27)):
        # The alternating polynomial in two Frobenius columns and a column of ones
        # is invariant under simultaneous translation. Add lower degree terms.
        alternating = []
        for i, j in product(range(3), repeat=2):
            if i != j:
                sign = 1 if (j - i) % 3 == 1 else -1
                alternating.append((tuple(low * (l == i) + high * (l == j) for l in range(3)), sign))
        jet = sparse(alternating + [((0, 0, 0), 1), ((low, 0, 0), 1), ((0, low, 0), -1)], p)
        # Recover the jet as the highest translation coefficient of a different,
        # genuinely inhomogeneous polynomial. Its width in every order is checked.
        outer = p * high
        word = multiply(jet, {(0, 0, 0): 1, (outer, 0, 0): 1}, p)
        expansion = shift(word, (0, 1, 2), p)
        assert max(a[0] for a in expansion) == outer
        assert {a[1:]: c for a, c in expansion.items() if a[0] == outer} == jet
        ranks = check_subsets(jet, p)
        assert all(r <= cut_rank(word, left, p) for left, r in ranks.items())
        marginal_count += test_marginals(jet, ranks, p)
        cut_count += len(ranks)
        words += 1
    assert marginal_count > 0
    print(f"Leading transfer: {words} inhomogeneous words, {cut_count} subset shifts, "
          f"{marginal_count} nonvacuous permutation marginal identities")


def rational_boolean_example():
    poly = {(0, 0, 0): 1}
    for i, j in combinations(range(3), 2):
        poly = multiply(poly, linear([int(k == j) - int(k == i) for k in range(3)]), 0)
    ranks = check_subsets(poly, 0)
    orders = [min(map(sum, translate(poly, point, 0))) for point in product((0, 1), repeat=3)]
    assert max(ranks.values()) == 3 and sorted(orders) == [1] * 6 + [3] * 2
    assert 2 * sum(orders) == len(orders) * max(map(sum, poly))
    print("Rational Vandermonde: 8 subset shifts and 8 Boolean points; the average order bound is attained")


def width_two_curves():
    # Both Frobenius extraction and the linear perturbation can be necessary.
    f2 = sparse([((0, 2), 1), ((0, 1), -1), ((4, 0), 1), ((2, 0), -1)], 2)
    secant = {(0, 1, 1): 1, (5, 0, 0): -1}
    # A tangent tensor whose three rational summands coincide on the moment curve.
    factors = []
    for i, exponent in enumerate((6, 3, 2)):
        alpha = tuple(exponent if i == j else 0 for j in range(3))
        factors.append({(0, 0, 0): 1, alpha: 1})
    tangent = sparse((term for i, j in combinations(range(3), 2)
                      for term in multiply(factors[i], factors[j], 3).items()), 3)
    cases = [(f2, 2), (secant, 3), (tangent, 3)]
    for poly, p in cases:
        n = len(next(iter(poly)))
        assert all(cut_rank(poly, cut, p) <= 2 for cut in subsets(n))
        for frobenius in (1, p):
            lifted = {tuple(frobenius * e for e in alpha): c for alpha, c in poly.items()}
            base = [{(i + 1,): 1} for i in range(n)]
            assert not substitute(lifted, base, 1, p)
            hits = set()
            for j, k in product(range(n), range(2)):
                curve = base.copy()
                curve[j] = sparse([*base[j].items(), ((k,), 1)], p)
                if substitute(lifted, curve, 1, p):
                    hits.add((j, k))
            assert hits
            if p == 2:
                assert all(k == 1 for _, k in hits)
    print("Width two: six formal secant, tangent and additive tests over GF(2)/GF(3)")


def pair_cut_rigidity():
    """Exhaust formal translation invariants in small difference-coordinate spaces."""
    total = accepted = 0
    for p, n, degree in ((2, 3, 3), (2, 4, 2), (3, 3, 2)):
        differences = [
            linear([int(i == k) - int(k == n - 1) for k in range(n)])
            for i in range(n - 1)
        ]
        exponents = [a for a in product(range(degree + 1), repeat=n - 1)
                     if sum(a) <= degree]
        basis = [substitute({a: 1}, differences, n, p) for a in exponents]
        cuts = [cut for size in (1, 2) for cut in combinations(range(n), size)]
        for coefficients in product(range(p), repeat=len(basis)):
            if not any(coefficients):
                continue
            poly = sparse(((exponent, value * factor)
                           for factor, member in zip(coefficients, basis) if factor
                           for exponent, value in member.items()), p)
            local = all(cut_rank(poly, cut, p) <= 2 for cut in cuts)
            additive = all(sum(digit_weight(e, p) for e in a) <= 1 for a in poly)
            assert local == additive, (p, n, poly)
            total += 1
            accepted += local

    for p in (2, 3, 5):
        first = linear([1, -1, 0, 0])
        second = linear([0, 0, 1, -1])
        obstruction = multiply(first, second, p)
        assert all(cut_rank(obstruction, (i,), p) == 2 for i in range(4))
        assert cut_rank(obstruction, (0, 2), p) == 4
        # Distinct, high Frobenius levels also give formal invariants.
        powers = [1, p, p**2]
        poly = sparse(((tuple(q * x for x in a), c)
                       for q, diff in zip(powers, (first, second, first))
                       for a, c in diff.items()), p)
        assert all(cut_rank(poly, cut, p) <= 2 for cut in subsets(4))
        assert shift(poly, tuple(range(4)), p) == {(0,) + a: c for a, c in poly.items()}
    print(f"Singleton/pair criterion: {total} formal invariants, {accepted} of additive form; "
          "mixed-product obstructions and Frobenius examples over GF(2), GF(3), and GF(5).")


def permutation_cut_counts():
    """Check the random-subset bound with all preimage counts computed exactly."""
    checked = 0
    strongest_depth = 0
    for size in range(2, 7):
        points = tuple(range(size))
        perms = list(permutations(points))
        masks = range(1 << size)
        positions = [tuple(i for i in points if mask & (1 << i)) for mask in masks]
        image = {perm: [sum(1 << perm[i] for i in subset) for subset in positions]
                 for perm in perms}
        if size <= 3:
            families = (family for length in range(2, len(perms) + 1)
                        for family in combinations(perms, length))
        elif size == 4:
            families = [family for length in (2, 3) for family in combinations(perms, length)]
            families.append(perms)
        else:
            even = [perm for perm in perms if sum(perm[i] > perm[j]
                    for i, j in combinations(points, 2)) % 2 == 0]
            rotations = [perm for perm in perms if all(
                         perm[i] == (perm[0] + i) % size for i in points)]
            paired = [perm for perm in perms if all(i // 2 == perm[i] // 2 for i in points)]
            families = [perms, even, rotations, paired]

        for family in families:
            # The deepest complete tree comes from the first k for which every
            # restriction outside a k-set has at least two completions.
            for k in range(2, size + 1):
                if all(min(Counter(tuple(perm[i] for i in fixed)
                                   for perm in family).values()) >= 2
                       for fixed in combinations(points, size - k)):
                    break
            depth = size - k + 1
            images = [{image[perm][mask] for perm in family} for mask in masks]
            preimages = [sum(target in possible for possible in images) for target in masks]
            assert sum(preimages) == sum(map(len, images))
            # E log_2 N(B) >= depth/2, using integer arithmetic.
            assert prod(preimages) >= 1 << (depth * (1 << (size - 1)))
            assert sum(preimages)**2 >= 1 << (2 * size + depth)
            assert max(map(len, images))**2 >= 1 << depth
            checked += 1
            strongest_depth = max(strongest_depth, depth)
    print(f"Permutation cut bound: {checked} supports, complete binary trees through depth "
          f"{strongest_depth}, exact preimage products.")


if __name__ == "__main__":
    exhaustive()
    inhomogeneous_words()
    rational_boolean_example()
    width_two_curves()
    pair_cut_rigidity()
    permutation_cut_counts()
