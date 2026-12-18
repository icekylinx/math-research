"""Finite binary checks for transfer to independent quotient coordinates."""

from itertools import combinations, product


def span(vectors):
    values = {0}
    for vector in vectors:
        values |= {value ^ vector for value in values}
    return values


def rank(space):
    return len(space).bit_length() - 1


def dot(a, b):
    return (a & b).bit_count() % 2


def extend_basis(basis, values):
    used = span(basis)
    for vector in sorted(values):
        if vector not in used:
            basis.append(vector)
            used |= {vector ^ old for old in used}


def dual_flags(layers, ambient):
    def annihilator(forms):
        return {point for point in ambient if all(not dot(point, form) for form in forms)}

    prefix = [span(set().union(*layers[:i])) for i in range(len(layers) + 1)]
    suffix = [span(set().union(*layers[i:])) for i in range(len(layers) + 1)]
    starts, ends = list(map(annihilator, suffix)), list(map(annihilator, prefix))
    for shift in (0, 1):
        for i in range(shift, len(prefix)):
            assert rank(prefix[i] & suffix[i - shift]) + rank(span(starts[i - shift] | ends[i])) == rank(ambient)
    return starts, ends


def flag_pairs(starts, ends):
    return list(zip(starts, ends)) + list(zip(starts[:-1], ends[1:]))


def sigma(starts, ends, dimension):
    strict = [dimension - rank(span(a | b)) for a, b in zip(starts, ends)]
    mixed = [dimension - rank(span(a | b)) - 1 for a, b in zip(starts[:-1], ends[1:])]
    return max(strict + mixed)


def is_generic(center, pairs, ambient):
    for left, right in pairs:
        whole = span(left | right)
        if len(span(whole | center)) != min(len(ambient), len(whole) * len(center)):
            return False
    return True


def lifted_cuts(starts, ends, center, ambient):
    center_basis = []
    extend_basis(center_basis, center)
    complement = center_basis.copy()
    extend_basis(complement, ambient)
    coordinates = {0: 0}
    for j, vector in enumerate(complement):
        coordinates.update({point ^ vector: bits | (1 << j) for point, bits in coordinates.items()})
    coset = {point: bits >> len(center_basis) for point, bits in coordinates.items()}
    first = [{coset[x] for x in level} for level in starts]
    last = [{coset[x] for x in level} for level in ends]
    quotient = first[-1]
    assert all(span(a | b) == quotient for a, b in zip(first, last))
    assert all(rank(span(a | b)) >= rank(quotient) - 1 for a, b in zip(first[:-1], last[1:]))

    common = []
    for ascending in first:
        for descending in reversed(last):
            extend_basis(common, ascending & descending)
    assert len(common) == rank(quotient) and span(common) == quotient
    for level in first + last:
        assert span(vector for vector in common if vector in level) == level

    entry = {vector: next(i for i, level in enumerate(first) if vector in level) for vector in common}
    common.sort(key=lambda vector: (entry[vector], vector in last[entry[vector]]))
    default = [next(point for point in ambient if coset[point] == vector) for vector in common]
    lifts = []
    for j in range(1, len(common)):
        i = entry[common[j - 1]]
        left = [next(point for point in starts[i] if coset[point] == vector) for vector in common[:j]]
        right = [next(point for point in ends[i] if coset[point] == vector) for vector in common[j:]]
        assert span(center_basis + left + right) == set(ambient)
        lifts.append(left + right)
    return center_basis, default, lifts


def check_flags():
    words = centers = cuts = none = 0
    for dimension in (2, 3):
        ambient = range(1 << dimension)
        spaces = {frozenset(span(vectors)) for size in range(dimension + 1)
                  for vectors in combinations(ambient, size)}
        layers = [space for space in spaces if rank(space) <= 2]
        for length in range(1, 4):
            for word in product(layers, repeat=length):
                if len(span(set().union(*word))) != len(ambient):
                    continue
                starts, ends = dual_flags(word, ambient)
                size = sigma(starts, ends, dimension)
                pairs = flag_pairs(starts, ends)
                good = [space for space in spaces if rank(space) == size and is_generic(space, pairs, ambient)]
                for center in good:
                    _, _, lifts = lifted_cuts(starts, ends, center, ambient)
                    cuts += len(lifts)
                words += 1
                centers += len(good)
                none += not good
    print(f"Binary flags: {words:,} grouped words, {centers:,} maximal centers, {cuts:,} cut lifts passed; "
          f"{none} words lacked a maximal center over GF(2)")


def multiply(left, right):
    result = set()
    for a, b in product(left, right):
        result ^= {tuple(x + y for x, y in zip(a, b))}
    return result


def paths_on_basis(paths, basis, q):
    """Each path is a product of q-th powers of binary forms, for q a power of two."""
    size = len(basis)
    results = []
    for path in paths:
        poly = {(0,) * size}
        for form in path:
            power = {tuple(q if j == i else 0 for j in range(size))
                     for i, vector in enumerate(basis) if dot(form, vector)}
            poly = multiply(poly, power)
        results.append(poly)
    return results


def leading(poly, center_dimension):
    # Reverse lexicographic comparison of the exponent tuple equals radix ordering
    # with weights (1, D+1, (D+1)^2, ...) for exponents at most D.
    best = max((alpha[:center_dimension] for alpha in poly), key=lambda alpha: alpha[::-1])
    return best, {alpha[center_dimension:] for alpha in poly if alpha[:center_dimension] == best}


def coefficient_rank(poly, cut):
    right = sorted({alpha[cut:] for alpha in poly})
    left = {alpha[:cut] for alpha in poly}
    rows = [sum(1 << j for j, tail in enumerate(right) if head + tail in poly) for head in left]
    return rank(span(rows))


def check_leading():
    a, u, v, b, c = 1, 2, 4, 8, 16
    # These are two diagonal width-two words. The highest center powers of
    # the two paths agree and cancel. The next nonzero coefficient has rank two.
    cases = [
        ([(a, u), (u, v), (v, b)], {0, u | v}, [(a ^ u, u ^ v, v ^ b), (u, u ^ v, v)]),
        ([(a, u, v), (u, v, b), (u, v, c)], span((u, v)),
         [(a ^ u ^ v, b ^ u, c ^ u ^ v), (u ^ v, b ^ u, u ^ v)]),
    ]
    words = cuts = 0
    for layers, center, paths in cases:
        ambient = range(len(span(set().union(*layers))))
        starts, ends = dual_flags(layers, ambient)
        center_basis, default, lifts = lifted_cuts(starts, ends, center, ambient)
        size = sigma(starts, ends, rank(set(ambient)))
        assert len(center_basis) == size and is_generic(center, flag_pairs(starts, ends), ambient)
        default = [vector ^ center_basis[j % size] for j, vector in enumerate(default)]
        assert any(basis != default for basis in lifts)
        for q in (1, 8, 128):
            p, r = paths_on_basis(paths, center_basis + default, q)
            exponent, coefficient = leading(p ^ r, size)
            assert exponent[::-1] < leading(p, size)[0][::-1] == leading(r, size)[0][::-1]
            ranks = []
            for i, basis in enumerate(lifts, start=1):
                shifted_p, shifted_r = paths_on_basis(paths, center_basis + basis, q)
                assert leading(shifted_p ^ shifted_r, size) == (exponent, coefficient)
                ranks.append(coefficient_rank(coefficient, i))
                cuts += 1
            assert max(ranks) == 2
            words += 1
    print(f"Leading transfer: {words} width-two words with cancellations, {cuts} lifted cut ranks passed")


if __name__ == "__main__":
    check_flags()
    check_leading()
