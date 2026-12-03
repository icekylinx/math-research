#!/usr/bin/env python3
"""Finite checks for Frobenius lifting and graded width-two words."""

from functools import reduce
from itertools import combinations, permutations, product
from operator import xor


def field_sum(values):
    return reduce(xor, values, 0)


class Field:
    def __init__(self, modulus):
        self.modulus = modulus
        self.degree = modulus.bit_length() - 1
        self.size = 1 << self.degree

    def mul(self, a, b):
        result = 0
        while b:
            if b & 1:
                result ^= a
            b >>= 1
            a <<= 1
            if a & self.size:
                a ^= self.modulus
        return result

    def power(self, a, exponent):
        result = 1
        while exponent:
            if exponent & 1:
                result = self.mul(result, a)
            a = self.mul(a, a)
            exponent >>= 1
        return result

    def rank(self, matrix):
        rows = list(map(list, matrix))
        rank = 0
        for j in range(len(rows[0])):
            pivot = next((i for i in range(rank, len(rows)) if rows[i][j]), None)
            if pivot is None:
                continue
            rows[rank], rows[pivot] = rows[pivot], rows[rank]
            inverse = self.power(rows[rank][j], self.size - 2)
            for i in range(rank + 1, len(rows)):
                scale = self.mul(rows[i][j], inverse)
                rows[i] = [a ^ self.mul(scale, b) for a, b in zip(rows[i], rows[rank])]
            rank += 1
        return rank


def check_moore(field):
    m = field.degree
    binary_tuples = list(product((0, 1), repeat=m))
    bases = minors = aliases = 0
    for basis in permutations(range(1, field.size), m):
        values = {field_sum(theta for theta, bit in zip(basis, bits) if bit) for bits in binary_tuples}
        if len(values) != field.size:
            continue
        bases += 1
        moore = [tuple(field.power(theta, 1 << e) for theta in basis) for e in range(2 * m)]
        for k in range(1, m + 1):
            for levels in combinations(range(m), k):
                assert field.rank([moore[e] for e in levels]) == k
                minors += 1
        for e in range(m):
            assert moore[e] == moore[e + m]
            aliases += 1

    # An invertible hidden frame with non-prime coefficients, and the full
    # linear coefficient matrix for its lifted Frobenius coordinates.
    alpha = 2
    frame = ((1, alpha, 0), (0, 1, field.mul(alpha, alpha)), (alpha, 0, 1))
    basis = tuple(1 << k for k in range(m))
    assert field.rank(frame) == len(frame)
    lift = [[field.power(field.mul(a, theta), 1 << e) for a in row for theta in basis]
            for row in frame for e in range(m)]
    assert field.rank(lift) == len(frame) * m
    points = wrong = nonzero = 0
    for blocks in product(binary_tuples, repeat=len(frame)):
        bits = sum(blocks, ())
        observed = [field_sum(theta for theta, bit in zip(basis, block) if bit) for block in blocks]
        latent = [field_sum(field.mul(a, x) for a, x in zip(row, observed)) for row in frame]
        actual = [field_sum(a for a, bit in zip(row, bits) if bit) for row in lift]
        assert actual == [field.power(x, 1 << e) for x in latent for e in range(m)]
        assert field.mul(latent[0], field.power(latent[1], 2)) == field.mul(actual[0], actual[m + 1])
        nonzero += bool(field.mul(actual[0], actual[m + 1]))
        # Forgetting the Frobenius on the hidden frame is a detectable error.
        wrong += actual[1] != field_sum(field.mul(a, field.power(x, 2))
                                        for a, x in zip(frame[0], observed))
        assert field.power(actual[0], 2) == actual[1]  # A Boolean relation despite full linear rank.
        points += 1
    assert wrong and nonzero
    print(f"GF({field.size}): {bases} bases, {minors:,} Moore row sets, {aliases} repeated levels, "
          f"{points} hidden-frame Boolean points ({wrong} detect untwisted coefficients)")


class Ring:
    """Sparse formal polynomials in a fixed number of variables over Field."""

    def __init__(self, field, variables):
        self.field = field
        self.zero_exponent = (0,) * variables
        self.variables = [tuple(int(i == j) for j in range(variables)) for i in range(variables)]

    def const(self, value):
        return {self.zero_exponent: value} if value else {}

    @staticmethod
    def add(*polynomials):
        result = {}
        for polynomial in polynomials:
            for exponent, coefficient in polynomial.items():
                result[exponent] = result.get(exponent, 0) ^ coefficient
        return {exponent: coefficient for exponent, coefficient in result.items() if coefficient}

    def mul(self, left, right):
        return self.add(*({tuple(a + b for a, b in zip(u, v)): self.field.mul(c, d)}
                          for u, c in left.items() for v, d in right.items()))

    def power(self, polynomial, exponent):
        result = self.const(1)
        while exponent:
            if exponent & 1:
                result = self.mul(result, polynomial)
            exponent >>= 1
            if exponent:
                polynomial = self.mul(polynomial, polynomial)
        return result

    def linear(self, coefficients):
        return {exponent: c for exponent, c in zip(self.variables, coefficients) if c}

    def compose(self, polynomial, images):
        return self.add(*(reduce(self.mul, (self.power(image, e) for image, e in zip(images, alpha) if e),
                                 self.const(c)) for alpha, c in polynomial.items()))

    def matrices(self, *factors):
        value = factors[0]
        for matrix in factors[1:]:
            value = [[self.add(*(self.mul(a, b) for a, b in zip(row, col)))
                      for col in zip(*matrix)] for row in value]
        return value


def graded_word(field, q, r):
    alpha = 2
    delta = field.mul(alpha, alpha)
    constants = [[[1, 0]], [[1, 0], [0, alpha]], [[0, 0], [1, 0]],
                 [[alpha, 0], [0, 1]], [[0], [1]]]
    grades = [(0,), (0, q), (0, q), (q, q + r), (q, q + r), (q + r,)]
    powers = (None, q, q, r, r, None)
    coefficients = (None, alpha, alpha, delta, delta, None)

    def rho(ring, cut, argument):
        one = ring.const(1)
        if powers[cut] is None:
            return [[one]]
        upper = ring.mul(ring.const(coefficients[cut]), ring.power(argument, powers[cut]))
        return [[one, upper], [{}, one]]

    def layer(ring, i, argument):
        center = [[ring.const(c) for c in row] for row in constants[i]]
        return ring.matrices(rho(ring, i, argument), center, rho(ring, i + 1, argument))

    ring = Ring(field, 2)
    y, t = ring.linear((1, 0)), ring.linear((0, 1))
    for cut in range(1, 5):
        assert rho(ring, cut, ring.add(y, t)) == ring.matrices(rho(ring, cut, y), rho(ring, cut, t))
    for i in range(5):
        local = layer(ring, i, y)
        added = ring.matrices(rho(ring, i, t), local, rho(ring, i + 1, t))
        assert layer(ring, i, ring.add(y, t)) == added
        for a, row in enumerate(local):
            for b, entry in enumerate(row):
                assert all(sum(e) == grades[i + 1][b] - grades[i][a] for e in entry)
        if i in (1, 2, 3):
            determinant = ring.add(ring.mul(local[0][0], local[1][1]), ring.mul(local[0][1], local[1][0]))
            assert bool(determinant) == (i != 2) and any(any(row) for row in local)

    def check_factorization(ring, coordinates):
        factors = [layer(ring, i, y) for i, y in enumerate(coordinates)]
        result = ring.matrices(*factors)[0][0]
        separated = [rho(ring, i, ring.add(a, b))
                     for i, (a, b) in enumerate(zip(coordinates, coordinates[1:]), 1)]
        folded = [[[ring.const(c) for c in row] for row in block] for block in constants]
        interleaved = [matrix for pair in zip(folded, separated) for matrix in pair] + [folded[-1]]
        assert ring.matrices(*interleaved)[0][0] == result

        def root(c, power):
            exponent = power.bit_length() - 1
            return field.power(c, 1 << (-exponent % field.degree))

        def factor(start, c, d, power):
            a, b = (ring.mul(ring.const(root(value, power)), ring.add(*coordinates[i:i + 2]))
                    for i, value in ((start, c), (start + 1, d)))
            return ring.power(ring.add(a, b), power)

        first = factor(0, field.mul(alpha, alpha), alpha, q)
        last = factor(2, delta, field.mul(alpha, delta), r)
        assert first and last and result == ring.mul(first, last)
        return first, last, result

    ring = Ring(field, 5)
    latent = [ring.linear(tuple(int(i == j) for j in range(5))) for i in range(5)]
    hidden = [ring.linear(tuple(int(i == j) ^ (alpha if j == i + 1 else 0) for j in range(5)))
              for i in range(5)]
    check_factorization(ring, latent)
    check_factorization(ring, hidden)

    # A radial line meeting the two factors at different points. The degrees
    # add, and neither factor's separate nonvanishing certifies their product.
    radial = Ring(field, 1)
    t = radial.linear((1,))
    first, last, result = check_factorization(radial, [t, {}, {}, {}, radial.add(t, radial.const(alpha))])
    assert (max(first), max(last), max(result)) == ((q,), (r,), (q + r,))
    evaluate = lambda poly, x: field_sum(field.mul(c, field.power(x, e)) for (e,), c in poly.items())
    assert evaluate(first, alpha) and evaluate(last, 0)
    assert all(not evaluate(result, x) for x in (0, alpha))


def evaluate(field, polynomial, coordinates):
    return field_sum(reduce(field.mul, (field.power(x, e) for x, e in zip(coordinates, exponent)), c)
                     for exponent, c in polynomial.items())


def weighted_homogenization():
    # x^11+x^2+1 divides x^(2^11)-x and has no binary roots. Since 11 is
    # prime, these two facts certify irreducibility.
    field = Field((1 << 11) | 5)
    alpha = 2
    assert field.power(alpha, field.size) == alpha
    modulus = 27
    ratio = alpha ^ 1  # L_1(1,1)/L_2(1,1) for the frame (X_1+alpha X_2, X_2).
    frame = ((1, alpha), (0, 1))
    assert field.rank(frame) == 2
    ring = Ring(field, 4)
    x, y, t, u = [{e: 1} for e in ring.variables]
    form_x = ring.add(x, ring.mul(ring.const(alpha), y))
    images = [ring.add(ring.const(ratio), ring.mul(t, form_x)),
              ring.add(ring.const(1), ring.mul(t, y)), ring.mul(ring.power(t, modulus), u)]
    direction_nodes = (0, 1, alpha)
    queries = 0
    orders = []
    for degree, use_lower_term in ((8, False), (64, True)):
        signed_powers = [sign * (1 << e) % modulus for e in range(degree.bit_length()) for sign in (-1, 1)]
        assert 0 not in signed_powers and len(set(signed_powers)) == len(signed_powers)
        # A sum of two nonconstant univariates, plus a constant, has cut rank two.
        word = {(degree, 0): 1, (0, degree): field.power(ratio, degree), (0, 0): alpha}
        if use_lower_term:
            word.update({(degree - 1, 0): 1, (0, degree - 1): field.power(ratio, degree - 1)})
        left = sorted({a for a, _ in word})
        right = sorted({b for _, b in word})
        assert field.rank([[word.get((a, b), 0) for b in right] for a in left]) == 2
        assert len({sum(e) for e in word}) > 1

        homogenized = {e + (degree - sum(e),): c for e, c in word.items()}
        expanded = ring.compose(homogenized, images)
        order = min(e[2] for e in expanded)
        leading = {e[:2] + (0, e[3]): c for e, c in expanded.items() if e[2] == order}
        assert all(e[0] + e[1] + modulus * e[3] == order for e in leading)
        assert len({e[3] for e in leading}) == 1
        expected = ring.power(ring.add(x, y), degree)
        if use_lower_term:
            expected = ring.mul(ring.mul(ring.const(field.power(ratio, degree - 2)), u), ring.add(x, y))
        assert leading == expected
        # Reuse variable t as the independent translation in direction a=(1,1).
        assert ring.compose(leading, [ring.add(x, t), ring.add(y, t), t, u]) == leading
        directions = [(s, field.power(s, 2)) for s in direction_nodes]
        values = [evaluate(field, leading, (hx, hy, 0, 1)) for hx, hy in directions]
        assert values[:2] == [0, 0] and values[2]
        hx, hy = directions[2]
        radial = Ring(field, 1)
        expanded_line = radial.compose(expanded, [radial.const(hx), radial.const(hy),
                                                  {radial.variables[0]: 1}, radial.const(1)])
        assert min(expanded_line) == (order,) and max(expanded_line) == (modulus * degree,)
        assert expanded_line[(order,)] == values[2]
        grid = range(1, modulus * degree + 2)
        assert grid.stop <= field.size
        hit = False
        for scale in grid:
            inverse = field.power(scale, field.size - 2)
            denominator = field.power(inverse, modulus)
            ox, oy = (field.mul(1 ^ field.mul(scale, h), denominator) for h in (hx, hy))
            value = evaluate(field, word, (ox ^ field.mul(alpha, oy), oy))
            cleared = field.mul(field.power(scale, modulus * degree), value)
            assert cleared == evaluate(field, expanded_line, (scale,))
            hit |= bool(value)
            queries += 1
        assert hit
        orders.append(order)
    assert orders == [8, 28]
    print(f"Weighted homogenization: two inhomogeneous hidden width-two words, orders {orders}, "
          f"{queries:,} exact GF(2^11) rational-curve evaluations")

    # With the valid modulus 5 and D=3, GF(4) has D+1 points but too few
    # nonzero scales. One certified curve is formal nonzero and misses them all.
    small = Field(0b111)
    assert {q * sign % 5 for q in (1, 2) for sign in (-1, 1)} == {1, 2, 3, 4}
    assert small.power(3, 3) == 1
    cleared_curve = {(0,): 1, (15,): 1}  # f=(X_1+alpha X_2)^3+1, a=(1,1), h=0.
    for scale in range(1, small.size):
        inverse = small.power(scale, small.size - 2)
        arg = small.mul(3, small.power(inverse, 5))
        original = small.power(arg, 3) ^ 1
        assert original == evaluate(small, cleared_curve, (scale,)) == 0
    print("Small-field example: 1+t^15 is formal nonzero and misses all three nonzero GF(4) scales")


if __name__ == "__main__":
    for modulus in (0b111, 0b1011):  # x^2+x+1 and x^3+x+1
        field = Field(modulus)
        check_moore(field)
        for q, r in ((1, 2), (2, 4), (8, 16)):
            graded_word(field, q, r)
    print("Six graded words: 24 additive laws, 30 covariances, six rank-one resets, "
          "and six radial degree sums (3, 6, 24 in each field)")
    weighted_homogenization()
