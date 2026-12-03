#!/usr/bin/env python3
"""Finite checks for digit symbols, interpolation, local orders, and plane lines."""

from collections import defaultdict
from functools import lru_cache
from itertools import combinations, product
from math import comb, prod


def digits(value, p, layers):
    return tuple(value // p**e % p for e in range(layers))


def weight(value, p):
    result = 0
    while value:
        value, digit = divmod(value, p)
        result += digit
    return result


def reduced(terms, p):
    result = defaultdict(int)
    for exponents, coefficient in terms:
        result[exponents] += coefficient
    return {exponents: value % p for exponents, value in result.items() if value % p}


def multiply(left, right, p):
    return reduced(
        ((tuple(x + y for x, y in zip(a, b)), c * d)
         for a, c in left.items() for b, d in right.items()),
        p,
    )


def power(polynomial, exponent, p, variables):
    result = {(0,) * variables: 1}
    for _ in range(exponent):
        result = multiply(result, polynomial, p)
    return result


def shift(polynomial, schedule, parameters, p, truncate=False):
    """Replace each scheduled variable by itself plus its assigned parameter."""
    expanded = {}
    result = []
    for exponents, coefficient in polynomial.items():
        choices = [
            range(exponent + 1) if cell in schedule else (0,)
            for cell, exponent in enumerate(exponents)
        ]
        for removed in product(*choices):
            orders = [0] * parameters
            for cell, parameter in schedule.items():
                orders[parameter] += removed[cell]
            if truncate and any(order >= p for order in orders):
                continue
            remaining = tuple(a - b for a, b in zip(exponents, removed))
            value = coefficient * prod(comb(a, b) for a, b in zip(exponents, removed))
            result.append((remaining + tuple(orders), value))
    for exponents, coefficient in reduced(result, p).items():
        order = exponents[-parameters:]
        expanded.setdefault(order, {})[exponents[:-parameters]] = coefficient
    return expanded


def independent_rows(rows, p):
    pivots = {}
    for index, row in enumerate(rows):
        row = list(row)
        for column, basis_row in pivots.items():
            if row[column]:
                factor = row[column]
                row = [(x - factor * y) % p for x, y in zip(row, basis_row)]
        if any(row):
            column = next(i for i, value in enumerate(row) if value)
            inverse = pow(row[column], -1, p)
            pivots[column] = [value * inverse % p for value in row]
            yield index


def coefficient_vectors(polynomial, left):
    vectors = defaultdict(dict)
    for exponents, coefficient in polynomial.items():
        left_key = tuple(exponents[i] for i in left)
        right_key = tuple(value for i, value in enumerate(exponents) if i not in left)
        vectors[right_key][left_key] = coefficient
    return vectors


def span_rank(vectors, p):
    columns = sorted({exponents for vector in vectors for exponents in vector})
    rows = ([vector.get(column, 0) for column in columns] for vector in vectors)
    return sum(1 for _ in independent_rows(rows, p))


def layer_counts(exponents, layers):
    return tuple(sum(exponents[e::layers]) for e in range(layers))


def check_symbol(polynomial, p, expect_carry=False, expect_lex_drop=False):
    variables = len(next(iter(polynomial)))
    degree = max(map(sum, polynomial))
    assert len({sum(exponents) for exponents in polynomial}) > 1
    assert shift(polynomial, dict.fromkeys(range(variables), 0), 1, p) == {(0,): polynomial}

    layers = 1
    while p**layers <= degree:
        layers += 1
    encoded = {
        tuple(d for exponent in exponents for d in digits(exponent, p, layers)): value
        for exponents, value in polynomial.items()
    }
    top_degree = max(map(sum, encoded))
    top = {exponents: value for exponents, value in encoded.items() if sum(exponents) == top_degree}
    grades = {layer_counts(exponents, layers) for exponents in top}
    grade = max(grades, key=lambda counts: counts[::-1])
    symbol = {exponents: value for exponents, value in top.items()
              if layer_counts(exponents, layers) == grade}
    if expect_lex_drop:
        assert len(grades) > 1 and len(symbol) < len(top)
    all_cells = {i: i % layers for i in range(variables * layers)}
    zero = (0,) * layers
    assert shift(top, all_cells, layers, p, truncate=True) == {zero: top}
    assert shift(symbol, all_cells, layers, p, truncate=True) == {zero: symbol}
    if expect_carry:
        full = shift(top, all_cells, layers, p)
        assert any(any(d >= p for d in order) for order in full)
        assert len(top) < len(encoded)

    rank_drops = mixed_orders = 0
    for mask in range(1 << variables):
        cut = {i for i in range(variables) if mask >> i & 1}
        left = tuple(i for i in all_cells if i // layers in cut)
        original_vectors = coefficient_vectors(polynomial, tuple(sorted(cut))).values()
        original_rank = span_rank(original_vectors, p)
        top_rank = span_rank(coefficient_vectors(top, left).values(), p)
        vectors = list(coefficient_vectors(symbol, left).values())
        rank = span_rank(vectors, p)
        assert rank <= top_rank <= original_rank
        rank_drops += rank < original_rank
        assert all(len({layer_counts(monomial, layers) for monomial in vector}) == 1
                   for vector in vectors)
        schedule = {i: i % layers for i in left}
        coefficients = shift(symbol, schedule, layers, p, truncate=True)
        for order, term in coefficients.items():
            assert prod(d + 1 for d in order) <= rank
            mixed_orders += sum(d != 0 for d in order) > 1
            for divisor in product(*(range(d + 1) for d in order)):
                remainder = tuple(d - b for d, b in zip(order, divisor))
                factor = prod(comb(d, b) for d, b in zip(order, divisor))
                composed = shift(coefficients[divisor], schedule, layers, p, truncate=True)
                expected = {exponents: value * factor % p for exponents, value in term.items()}
                assert composed[remainder] == expected
            shifted_vectors = coefficient_vectors(term, left)
            assert span_rank(vectors + list(shifted_vectors.values()), p) == rank
            for right, vector in shifted_vectors.items():
                left_grade = tuple(a - b - c for a, b, c
                                   in zip(grade, layer_counts(right, layers), order))
                assert all(layer_counts(monomial, layers) == left_grade for monomial in vector)
    return rank_drops, mixed_orders


def check_digit_symbols():
    for p in (2, 3):
        x_minus_z = {(1, 0, 0): 1, (0, 0, 1): p - 1}
        y_minus_z = {(0, 1, 0): 1, (0, 0, 1): p - 1}
        carry_product = multiply(power(x_minus_z, p - 1, p, 3), y_minus_z, p)
        carry = reduced([*carry_product.items(), *x_minus_z.items(), ((0, 0, 0), 1)], p)
        check_symbol(carry, p, expect_carry=True)
        mixed_product = multiply(x_minus_z, y_minus_z, p)
        mixed = reduced([*power(x_minus_z, p + 1, p, 3).items(),
                         *mixed_product.items(), ((0, 0, 0), 1)], p)
        rank_drops, mixed_orders = check_symbol(mixed, p, expect_lex_drop=True)
        assert rank_drops and mixed_orders

    p = 3
    additive_difference = {(1, 0): 1, (p, 0): 1, (0, 1): p - 1, (0, p): p - 1}
    obstruction = power(additive_difference, 2, p, 2)
    raw_rank = span_rank(coefficient_vectors(obstruction, (0,)).values(), p)
    assert raw_rank == 3
    assert shift(obstruction, {0: 0}, 1, p)[(p + 1,)] == {(0, 0): 2}
    assert prod(d + 1 for d in digits(p + 1, p, 2)) == 4 > raw_rank
    check_symbol(obstruction, p, expect_lex_drop=True)


def field_tables(p, modulus):
    dimension = len(modulus)
    size = p**dimension
    words = [digits(value, p, dimension) for value in range(size)]

    def encode(coefficients):
        return sum((value % p) * p**e for e, value in enumerate(coefficients))

    def multiply_words(left, right):
        result = [0] * (2 * dimension - 1)
        for i, a in enumerate(left):
            for j, b in enumerate(right):
                result[i + j] += a * b
        for e in range(len(result) - 1, dimension - 1, -1):
            for j, coefficient in enumerate(modulus):
                result[e - dimension + j] -= result[e] * coefficient
        return encode(result[:dimension])

    addition = [[encode(a + b for a, b in zip(left, right)) for right in words]
                for left in words]
    multiplication = [[multiply_words(left, right) for right in words] for left in words]
    negatives = [row.index(0) for row in addition]
    assert all(1 in row for row in multiplication[1:])
    return addition, multiplication, negatives


def check_newton():
    configurations = ((2, (1, 1)), (2, (1, 1, 0)), (3, (0,)), (3, (1, 0)))
    spaces = 0
    for p, modulus in configurations:
        addition, multiplication, negatives = field_tables(p, modulus)
        size = len(addition)
        # Reverse the usual basis order to exercise a second ordering of the field.
        nodes = [sum(d * p**(len(modulus) - 1 - e)
                     for e, d in enumerate(digits(j, p, len(modulus)))) for j in range(size)]
        polynomial = [1]
        evaluations = []
        weights = [weight(j, p) for j in range(size)]
        for j in range(size):
            assert all(not value or weights[e] <= weights[j] for e, value in enumerate(polynomial))
            assert len(polynomial) == j + 1 and polynomial[-1] == 1
            row = []
            for node in nodes:
                value = 0
                for coefficient in reversed(polynomial):
                    value = addition[multiplication[node][value]][coefficient]
                row.append(value)
            assert row[j] and not any(row[:j])
            evaluations.append(row)
            update = [multiplication[negatives[nodes[j]]][c] for c in polynomial] + [0]
            polynomial = [addition[a][b] for a, b in zip(update, [0] + polynomial)]

        for degree in (size - 2, size - 1):
            for variables in (1, 2, 3):
                bounded = [a for a in product(range(degree + 1), repeat=variables) if sum(a) <= degree]
                assert len(bounded) == comb(degree + variables, variables)
                for budget in range(degree + 1):
                    indices = [a for a in bounded if sum(weights[j] for j in a) <= budget]
                    # Basis polynomials and indexed node tuples have the same
                    # cardinality as the monomial basis. Check triangularity.
                    assert len({tuple(nodes[j] for j in a) for a in indices}) == len(indices)
                    for i, a in enumerate(indices):
                        assert all(evaluations[u][u] for u in a)
                        for b in indices[:i]:
                            assert any(not evaluations[u][v] for u, v in zip(a, b))
                    spaces += 1
    return spaces


@lru_cache(None)
def recursive_order(exponents, p):
    if len(exponents) == 1:
        return 0
    parts = defaultdict(list)
    for exponent in exponents:
        quotient, residue = divmod(exponent, p)
        parts[residue].append(quotient)
    orders = [recursive_order(tuple(part), p) for part in parts.values()]
    largest = max(orders)
    return p * largest + orders.count(largest) - 1


def check_vanishing_orders():
    count = 0
    for p in (2, 3, 5):
        examples = [(0, p), (0, 1, p, p + 1), (1, 1 + p**4), tuple(range(p))]
        examples += [exponents for size in range(1, 5) for exponents in combinations(range(16), size)]
        for exponents in examples:
            taylor = ([comb(exponent, order) % p for exponent in exponents]
                      for order in range(max(exponents) + 1))
            pivots = list(independent_rows(taylor, p))
            assert len(pivots) == len(exponents)
            direct_order = pivots[-1]
            assert direct_order == recursive_order(exponents, p), (p, exponents, direct_order)
            count += 1
    return count


def check_plane_periods():
    """Test the projective quartets in large extensions, including proper subfields."""
    configurations = ((2, (1, 0, 1, 0, 0)), (2, (1, 1, 0, 0, 0, 0)), (3, (1, 2, 0, 0, 0)))
    frames = 0
    for p, modulus in configurations:
        add, mul, neg = field_tables(p, modulus)
        q = len(add)
        reciprocal = [None] + [row.index(1) for row in mul[1:]]
        theta = p  # The residue class of the polynomial variable has full degree.
        pole = next(t for t in range(q) if t not in (0, 1, theta))
        # Send infinity to zero and the other three projective points to finite values.
        base = (0,) + tuple(reciprocal[add[t][neg[pole]]] for t in (0, 1, theta))
        quartets = []
        used = set()
        for shift_value in range(q):
            quartet = tuple(add[value][shift_value] for value in base)
            if used.isdisjoint(quartet):
                quartets.append(quartet)
                used.update(quartet)
            if len(quartets) == 3:
                break
        assert len(quartets) == 3

        # A slope map is determined up to a scalar by its zero and its pole.
        # Include every exceptional direction of our configuration and infinity.
        exceptional = sorted(used) + [None]
        for zero in exceptional:
            for pole in exceptional:
                if zero == pole:
                    continue
                quartet = next(block for block in quartets if zero not in block and pole not in block)
                assert any(value not in (zero, pole) for value in quartets[0][:3])
                slopes = []
                for value in quartet:
                    top = 1 if zero is None else add[value][neg[zero]]
                    bottom = 1 if pole is None else add[value][neg[pole]]
                    slopes.append(mul[top][reciprocal[bottom]])
                u, v, w, x = slopes
                numerator = mul[add[u][neg[w]]][add[v][neg[x]]]
                denominator = mul[add[u][neg[x]]][add[v][neg[w]]]
                assert mul[numerator][reciprocal[denominator]] == theta
                ratios = [mul[value][reciprocal[u]] for value in slopes]
                # Smallest additive subspace containing 1 and stable under all ratios.
                span = {0, 1}
                frontier = [1]
                while frontier and len(span) < q:
                    current = frontier.pop()
                    for value in [mul[current][r] for r in ratios] + [add[current][a] for a in tuple(span)]:
                        if value not in span:
                            span.add(value)
                            frontier.append(value)
                assert len(span) == q
                frames += 1
    return frames


if __name__ == "__main__":
    check_digit_symbols()
    print("PASS: digit symbols and subset shifts over GF(2) and GF(3), including the raw obstruction.")
    print(f"PASS: dimension-exact Newton interpolation in {check_newton()} spaces over GF(3), GF(4), GF(8), and GF(9).")
    print(f"PASS: exact spectrum recursion on {check_vanishing_orders()} exponent sets.")
    print(f"PASS: cross-ratios and the additive period span in {check_plane_periods()} projective frames over GF(32), GF(64), and GF(243).")
