#!/usr/bin/env python3
"""Exact finite checks for leading jets, cut ranks, and the final query grid."""

from fractions import Fraction
from functools import cache
from itertools import product
from math import comb, prod
from random import Random


def sparse(terms, p):
    result = {}
    for monomial, coefficient in terms:
        new = result.get(monomial, 0) + coefficient
        if p:
            new %= p
        if new:
            result[monomial] = new
        else:
            result.pop(monomial, None)
    return result


def multiply(left, right, p):
    return sparse(
        ((tuple(a + b for a, b in zip(u, v)), c * d)
         for u, c in left.items() for v, d in right.items()), p
    )


def power(polynomial, exponent, variables, p):
    result = {(0,) * variables: 1}
    while exponent:
        if exponent % 2:
            result = multiply(result, polynomial, p)
        exponent //= 2
        if exponent:
            polynomial = multiply(polynomial, polynomial, p)
    return result


def substitute(polynomial, images, variables, p):
    terms = []
    for exponents, coefficient in polynomial.items():
        term = {(0,) * variables: coefficient}
        for image, exponent in zip(images, exponents):
            term = multiply(term, power(image, exponent, variables, p), p)
        terms.extend(term.items())
    return sparse(terms, p)


def linear(coefficients):
    variables = len(coefficients)
    return {tuple(int(i == j) for j in range(variables)): c
            for i, c in enumerate(coefficients) if c}


def translate(polynomial, anchor, p):
    terms = []
    for exponents, coefficient in polynomial.items():
        factors = []
        for exponent, center in zip(exponents, anchor):
            row = [(j, comb(exponent, j) * center ** (exponent - j))
                   for j in range(exponent + 1)]
            factors.append([(j, c % p if p else c) for j, c in row
                            if (c % p if p else c)])
        for choice in product(*factors):
            indices, coefficients = zip(*choice)
            terms.append((indices, coefficient * prod(coefficients)))
    return sparse(terms, p)


def evaluate(polynomial, point, p):
    value = sum(c * prod(x ** e for x, e in zip(point, alpha))
                for alpha, c in polynomial.items())
    return value % p if p else value


def matrix_rank(matrix, p):
    rows = [list(row) if p else [Fraction(x) for x in row] for row in matrix]
    pivot_row = 0
    for j in range(len(rows[0])):
        pivot = next((i for i in range(pivot_row, len(rows)) if rows[i][j]), None)
        if pivot is None:
            continue
        rows[pivot_row], rows[pivot] = rows[pivot], rows[pivot_row]
        base = rows[pivot_row]
        inverse = pow(base[j], -1, p) if p else 1 / base[j]
        for i in range(pivot_row + 1, len(rows)):
            scale = rows[i][j] * inverse
            if scale:
                rows[i] = [((x - scale * y) % p if p else x - scale * y)
                           for x, y in zip(rows[i], base)]
        pivot_row += 1
    return pivot_row


def cut_ranks(polynomial, p):
    n = len(next(iter(polynomial)))
    ranks = []
    for i in range(1, n):
        prefixes = sorted({alpha[:i] for alpha in polynomial})
        suffixes = sorted({alpha[i:] for alpha in polynomial})
        ranks.append(matrix_rank([[polynomial.get(a + b, 0) for b in suffixes]
                                  for a in prefixes], p))
    return ranks


def digit_weight(exponent, p):
    if not p:
        return exponent
    weight = 0
    while exponent:
        exponent, digit = divmod(exponent, p)
        weight += digit
    return weight


@cache
def budget(dimension, p):
    if not p:
        return dimension - 1
    return max([0] + [size - 1 + budget(dimension // size, p)
                      for size in range(2, min(p, dimension) + 1)])


def check_jet(form, anchor, p):
    n = len(anchor)
    original_ranks = cut_ranks(form, p)
    width = max(original_ranks, default=1)
    translated = translate(form, anchor, p)
    order = min(map(sum, translated))
    jet = {a: c for a, c in translated.items() if sum(a) == order}
    jet_ranks = cut_ranks(jet, p)
    assert all(j <= w for j, w in zip(jet_ranks, original_ranks))

    normalized = sparse(((a, c * prod(x ** e for x, e in zip(anchor, a)))
                         for a, c in jet.items()), p)
    prefix_sums = [linear([int(j < i) for j in range(n - 1)]) for i in range(n)]
    differences = [linear([int(j == i + 1) - int(j == i) for j in range(n)])
                   for i in range(n - 1)]
    quotient = substitute(normalized, prefix_sums, n - 1, p)
    assert quotient and substitute(quotient, differences, n, p) == normalized
    assert all(r <= w for r, w in zip(cut_ranks(quotient, p), jet_ranks))
    assert all(digit_weight(e, p) <= budget(jet_ranks[i], p)
               for a in quotient for i, e in enumerate(a))
    assert max(sum(digit_weight(e, p) for e in a) for a in jet) <= (
        (n - 1) * budget(width, p)
    )
    assert all(digit_weight(e, p) <= 2 * budget(width, p) for a in jet for e in a)
    if not p or max(max(a) for a in form) < p:
        assert order <= (n - 1) * (width - 1)
        assert max(max(a) for a in jet) <= 2 * (width - 1)
    return order, jet, width


def check_grid(form, lower_terms, anchor, p):
    n = len(anchor)
    degree = sum(next(iter(form)))
    order, jet, _ = check_jet(form, anchor, p)
    assert lower_terms and all(sum(a) < degree for a in lower_terms)
    assert not p or p > degree
    f = sparse(list(form.items()) + list(lower_terms.items()), p)
    assert all(top <= full for top, full in zip(cut_ranks(form, p), cut_ranks(f, p)))
    for direction in product(range(order + 1), repeat=n):
        leading = evaluate(jet, direction, p)
        if leading:
            break
    else:
        raise AssertionError("the jet vanished on its ordinary degree grid")
    line = substitute(f, [linear([a, h]) for a, h in zip(anchor, direction)], 2, p)
    coefficients = {t: c for (r, t), c in line.items() if r == degree - order}
    assert max(coefficients) == order and coefficients[order] == leading
    assert any(evaluate(line, (r, t), p)
               for r in range(degree + 1) for t in range(order + 1))
    return any(t < order for t in coefficients)


def compositions(total, length):
    if length == 1:
        yield (total,)
    else:
        for first in range(total + 1):
            for rest in compositions(total - first, length - 1):
                yield (first,) + rest


def exhaustive_jets():
    checked = positive = 0
    for p, max_degree in [(2, 3), (3, 2)]:
        for degree in range(max_degree + 1):
            exponents = list(compositions(degree, 3))
            for coefficients in product(range(p), repeat=len(exponents)):
                form = sparse(zip(exponents, coefficients), p)
                if form:
                    order, _, _ = check_jet(form, (1, p - 1, 1), p)
                    checked += 1
                    positive += order > 0
    return checked, positive


def sampled_grids():
    rng = Random(20261118)
    checked = mixed = positive = 0
    for p in (0, 5, 7, 11):
        anchor = (1, 2, 3)
        for degree in range(1, 5):
            for _ in range(15):
                order = rng.randrange(degree + 1)
                # The linear factor vanishes at the anchor, while X_1 does not.
                vanishing = linear([2, -1, 0])
                form = multiply(power(vanishing, order, 3, p),
                                {(degree - order, 0, 0): 1}, p)
                scalar = rng.randrange(1, p or 7)
                form = sparse(((a, c * scalar) for a, c in form.items()), p)
                below = [(a, rng.randrange(-5, 6)) for d in range(degree)
                         for a in compositions(d, 3)]
                lower = sparse(below, p) or {(0, 0, 0): 1}
                mixed += check_grid(form, lower, anchor, p)
                checked += 1
                positive += order > 0
    return checked, positive, mixed


def check_quadratic_field_grid(form):
    # Use theta^2 = -1 over F3, with t in the prime subfield and r in F9.
    lower = [((0, 0, 3), 1), ((0, 0, 2), 1)]
    f = sparse(list(form.items()) + lower, 3)
    line = substitute(f, [linear([1, 1]), linear([1, 0]), linear([1, 0])], 2, 3)
    assert {t: c for (r, t), c in line.items() if r == 2} == {0: 1, 2: 1}

    def horner(r, t):
        a, b = r
        x = y = 0
        for k in range(4, -1, -1):
            constant = sum(c * t ** j for (i, j), c in line.items() if i == k)
            x, y = (a * x - b * y + constant) % 3, (a * y + b * x) % 3
        return x, y

    r_values = [(0, 0), (1, 0), (2, 0), (0, 1), (1, 1)]
    assert any(horner(r, t) != (0, 0) for r in r_values for t in range(3))


def sharp_and_frobenius():
    for p in (0, 7):
        # Each cut crosses exactly one quadratic difference factor.
        form = {(0, 0, 0, 0): 1}
        for i in range(3):
            delta = linear([int(j == i + 1) - int(j == i) for j in range(4)])
            form = multiply(form, power(delta, 2, 4, p), p)
        order, jet, width = check_jet(form, (1, 1, 1, 1), p)
        assert (order, width, max(max(a) for a in jet)) == (6, 3, 4)

    # Good characteristic can mean p > individual degree but p <= total degree.
    form = multiply(power(linear([1, -1, 0]), 2, 3, 3),
                    power(linear([0, 0, 1]), 2, 3, 3), 3)
    assert max(max(a) for a in form) == 2 < 3 <= sum(next(iter(form)))
    assert check_jet(form, (1, 1, 1), 3)[0] == 2
    check_quadratic_field_grid(form)

    for p, e in [(2, 3), (3, 2), (5, 3)]:
        q = p ** e
        form = sparse([((q, 0, q), 1), ((0, 2 * q, 0), -1)], p)
        for t in range(1, p):
            anchor = (1, t, t * t % p)
            order, jet, width = check_jet(form, anchor, p)
            assert (order, width) == (q, 2)
            assert max(sum(digit_weight(e, p) for e in a) for a in jet) == 1

    # Graded additive representation in characteristic two, states c,a,d,b.
    n = 4
    N = [[int((i, j) in {(1, 3), (2, 3), (0, 1), (0, 2)})
          for j in range(n)] for i in range(n)]
    M = [[int((i, j) == (0, 3)) for j in range(n)] for i in range(n)]
    for left, right in product((N, M), repeat=2):
        assert all(sum(left[i][k] * right[k][j] for k in range(n)) % 2 == 0
                   for i in range(n) for j in range(n))
    rho = [[sparse([((0, 0), int(i == j)), ((1, 0), N[i][j]),
                    ((0, 1), M[i][j])], 2) for j in range(n)] for i in range(n)]
    diagonal = multiply(rho[1][1], rho[0][3], 2)
    antidiagonal = multiply(rho[1][3], rho[0][1], 2)
    determinant = sparse(list(diagonal.items()) + list(antidiagonal.items()), 2)
    assert determinant == {(2, 0): 1, (0, 1): 1}
    assert not substitute(determinant, [{(1,): 1}, {(2,): 1}], 1, 2)


if __name__ == "__main__":
    exhaustive, positive = exhaustive_jets()
    print(f"{exhaustive:,} exhaustive finite-field jets, {positive:,} of positive order")
    grids, positive, mixed = sampled_grids()
    print(f"{grids} exact grids over Q, F5, F7, F11; {positive} positive jets, "
          f"{mixed} selected coefficients with lower-degree terms")
    sharp_and_frobenius()
    print("Sharp degree bounds, p > individual degree (F9 grid), and both Frobenius examples passed")
