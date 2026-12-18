"""Finite regression checks for the shared-parameter substitution and rank tests."""

from functools import lru_cache
from itertools import product
from math import gcd, isqrt, prod


def digits(exponent, characteristic):
    weights = []
    place = 1
    while exponent:
        exponent, coefficient = divmod(exponent, characteristic)
        weights.extend([place] * coefficient)
        place *= characteristic
    return weights


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def slots(n, k, powers, characteristic):
    # Choose primes and residues by the rules used in the manuscript.
    result = []
    m = n * (2 * len(powers) - 1) + 2
    while len(result) < k:
        if is_prime(m) and gcd(characteristic, m) == 1:
            residues = {q % m for q in powers}
            if len(residues) == len(powers):
                used = set()
                coordinates = []
                for i in range(n):
                    for a in range(1, m):
                        new = {a * q % m for q in powers}
                        if used.isdisjoint(new):
                            coordinates.append(a)
                            used.update(new)
                            break
                    else:
                        raise AssertionError("greedy residue allocation failed")
                result.append((m, coordinates))
        m += 1
    return result


def expand(copies, weights, modulus, p):
    # This computation takes place in F_p[s]/(s^N-1).
    coeffs = {0: 1}
    for i, q in copies:
        new = {}
        for exponent, value in coeffs.items():
            for slot in weights:
                power = (exponent + q * slot[i]) % modulus
                new[power] = (new.get(power, 0) + value) % p
        coeffs = {a: c for a, c in new.items() if c}
    return coeffs


def independent_rows(images, p):
    basis = {}
    for _, row in images:
        row = row.copy()
        while row:
            pivot = min(row)
            if pivot not in basis:
                scale = pow(row[pivot], -1, p)
                basis[pivot] = {j: (x * scale) % p for j, x in row.items()}
                break
            scale = row[pivot]
            for j, x in basis[pivot].items():
                y = (row.get(j, 0) - scale * x) % p
                if y:
                    row[j] = y
                else:
                    row.pop(j, None)
        else:
            return False
    return True


def check_residue_maps():
    total = 0
    for p in (2, 3, 5, 101):
        for n, k, degree in ((2, 2, 12), (3, 2, 12), (3, 3, 10)):
            powers = []
            q = 1
            while q <= degree:
                powers.append(q)
                q *= p
            selected = slots(n, k, powers, p)
            N = prod(m for m, _ in selected)
            # A slot in a different stage contributes only multiples of N.
            old_prime = next(m for m in range(2, N + 2)
                             if is_prime(m) and N % m)
            M = old_prime * N
            assert M % N == 0 and (M // old_prime) % N == 0
            weights = [[M // m * a for a in coords] for m, coords in selected]
            images = []
            for exponents in product(range(degree + 1), repeat=n):
                if sum(exponents) > degree:
                    continue
                copies = [(i, q) for i, a in enumerate(exponents)
                          for q in digits(a, p)]
                if len(copies) <= k:
                    images.append((exponents, expand(copies, weights, N, p)))
            # Full column independence tests every coefficient combination,
            # including mixtures of weights and ordinary degrees.
            assert independent_rows(images, p)
            total += len(images)
    print(f"12 residue substitutions, {total} basis monomials")


def check_sliding_tests():
    # A two-by-two matrix over F_2 is encoded as two bit-packed rows.
    def multiply(a, b):
        def row_times(row):
            return ((b & 3) if row & 1 else 0) ^ ((b >> 2) if row & 2 else 0)
        return row_times(a & 3) | (row_times(a >> 2) << 2)

    table = [[multiply(a, b) for b in range(16)] for a in range(16)]
    ranks = [0 if not a else 2 if a & 3 and a >> 2 and a & 3 != a >> 2 else 1
             for a in range(16)]
    length = 4
    intervals = [(i, j) for i in range(length) for j in range(i, length)]
    index = {pair: pos for pos, pair in enumerate(intervals)}
    profiles = set()
    for word in product(range(16), repeat=length):
        profile = []
        for i in range(length):
            value = 9  # identity
            for j in range(i, length):
                value = table[value][word[j]]
                profile.append(ranks[value])
        profiles.add(tuple(profile))

    @lru_cache(maxsize=None)
    def tests(profile, left, right):
        at = lambda i, j: profile[index[i, j]]
        rank = at(left, right)
        i0 = next(i for i in range(left, right + 1) if at(left, i) == rank)
        needed = [(left, i0)]
        assert i0 == left or at(left, i0 - 1) > rank
        for i in range(i0, right):
            j = max(j for j in range(left, i + 1) if at(j, i) == rank)
            assert j == i or at(j + 1, i) > rank
            assert at(j, i + 1) == rank
            needed.append((j, i + 1))
        return [index[pair] for pair in needed]

    comparable = 0
    for generic in profiles:
        for special in profiles:
            if any(a < b for a, b in zip(generic, special)):
                continue
            comparable += 1
            for left, right in intervals:
                target = index[left, right]
                if generic[target] and all(generic[j] == special[j]
                                           for j in tests(generic, left, right)):
                    assert generic[target] == special[target]
    print(f"65,536 matrix words, {len(profiles)} profiles, "
          f"{comparable} comparable profile pairs")


if __name__ == "__main__":
    check_residue_maps()
    check_sliding_tests()
