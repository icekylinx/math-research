"""Finite regression checks for the ordered join and rate arithmetic."""

from bisect import bisect_left, bisect_right
from fractions import Fraction
from itertools import islice
from math import comb
from random import Random

import certify_space as certificate
from extract_block import (deletion_supports, extract, masks_of_size,
                           ordered_sums, rank_cover, reserve_representatives,
                           reserve_supports, support_size)


def ordered_band_join(left, right_span, capacity):
    """Yield tag pairs, using one page and a right-span reader."""
    left = iter(left)
    while page := list(islice(left, capacity)):
        lower = [lo for _, lo, _ in page]
        upper = [hi for _, _, hi in page]
        for key, right_tag in right_span(lower[0], upper[-1]):
            first = bisect_left(upper, key)
            last = bisect_right(lower, key)
            for index in range(first, last):
                yield page[index][0], right_tag


def test_join():
    generator = Random(17)
    for _ in range(300):
        low = sorted(generator.randrange(-8, 12) for _ in range(generator.randrange(30)))
        high = sorted(generator.randrange(-8, 12) for _ in low)
        left = [(i, lo, max(lo, hi)) for i, (lo, hi) in enumerate(zip(low, high))]
        right = [(generator.randrange(-12, 16), i) for i in range(generator.randrange(30))]
        right.sort()
        def span(lo, hi):
            return ((key, tag) for key, tag in right if lo <= key <= hi)
        actual = list(ordered_band_join(left, span, generator.randrange(1, 8)))
        expected = [(i, j) for i, lo, hi in left for key, j in right if lo <= key <= hi]
        assert sorted(actual) == sorted(expected)


def filtered_span_reader(raw, capacity):
    """Model sparse gap jumps on a materialized, sorted raw stream."""
    keys = [key for key, _, _ in raw]
    gap_starts, gap_ends = [], []
    previous = -1
    emitted = None
    for index, (key, _, valid) in enumerate(raw):
        if valid and key != emitted:
            if index - previous > capacity:
                gap_starts.append(previous + 1)
                gap_ends.append(index)
            previous, emitted = index, key
    if len(raw) - previous - 1 > capacity:
        gap_starts.append(previous + 1)
        gap_ends.append(len(raw))

    def span(lower, upper):
        index = bisect_left(keys, lower)
        emitted = None
        while index < len(raw) and keys[index] <= upper:
            gap = bisect_right(gap_starts, index) - 1
            if gap >= 0 and index <= gap_ends[gap]:
                index = gap_ends[gap]
                if index == len(raw) or keys[index] > upper:
                    return
            key, tag, valid = raw[index]
            if valid and key != emitted:
                yield key, tag
                emitted = key
            index += 1
    return span


def test_filtered_spans():
    generator = Random(48)
    for _ in range(100):
        capacity = generator.randrange(1, 13)
        raw = sorted((generator.randrange(-15, 16), tag, generator.randrange(5) == 0)
                     for tag in range(100))
        expected = {}
        for key, tag, valid in raw:
            if valid:
                expected.setdefault(key, tag)
        span = filtered_span_reader(raw, capacity)
        for lower in range(-17, 18):
            for upper in range(lower, 18):
                assert list(span(lower, upper)) == [
                    (key, tag) for key, tag in expected.items() if lower <= key <= upper
                ]


def test_support():
    for size in range(1, 9):
        middle = size // 2
        for width in range(size // 2 + 1, size + 1):
            cover = tuple(rank_cover(size, width))
            assert all(mask.bit_count() == width for mask in cover)
            for rank in range(middle + 1):
                for member in masks_of_size(size, rank):
                    containing = sum(member & ~mask == 0 for mask in cover)
                    assert containing * comb(width-rank, middle-rank) >= comb(size-rank, middle-rank)
    weights = [-4, 0, 2, 2, 5, 9]
    chosen, count = extract(weights, 4)
    assert count == support_size([weights[i] for i in chosen])
    candidates = set(rank_cover(len(weights), 4))
    assert count == max(support_size([w for i, w in enumerate(weights) if mask >> i & 1])
                        for mask in candidates)


def test_combined_supports():
    generator = Random(19)
    for size in range(10):
        for _ in range(20):
            weights = [generator.randrange(-3, 4) for _ in range(size)]
            assert deletion_supports(weights) == [
                support_size(weights[:i] + weights[i+1:]) for i in range(size)
            ]
            split = size // 2
            supports = reserve_supports(weights[:split], weights[split:])
            assert supports == [support_size(weights[:i]) for i in range(split, size + 1)]
            proxies = [split+i+1-count.bit_length() for i, count in enumerate(supports)]
            assert proxies == sorted(proxies)
            for step in range(1, 5):
                kept = reserve_representatives(split, supports, step)
                assert len(kept) == len({proxy // step for proxy in proxies})
                assert all(any(j >= i and 0 <= proxies[j]-proxy < step
                               for j in kept) for i, proxy in enumerate(proxies))

def test_quadratics():
    generator = Random(71)
    for _ in range(600):
        a, b, c, d, surplus = (Fraction(generator.randrange(-24, 25), 7) for _ in range(5))
        quadratic = (b-a)*(d-c)
        linear = (b-a)*c+(d-c)*a
        points = [Fraction(0), Fraction(1)]
        if quadratic:
            points.append(min(Fraction(1), max(Fraction(0), -linear/(2*quadratic))))
        expected = all((a+(b-a)*t)*(c+(d-c)*t)+surplus > 0 for t in points)
        assert certificate.positive_affine_product((a, b), (c, d), surplus) == expected


def test_witness_payloads():
    generator = Random(3)
    for _ in range(100):
        weights = [generator.randrange(-8, 9) for _ in range(8)]
        split = len(weights) // 2
        target = sum(weight for weight in weights if generator.randrange(2))
        left = dict(ordered_sums(weights[:split]))
        right = dict(ordered_sums(weights[split:]))
        value, local = next((value, mask) for value, mask in right.items()
                            if target - value in left)
        mask = left[target-value] | (local << split)
        assert sum(w for i, w in enumerate(weights) if mask >> i & 1) == target


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    test_join()
    test_filtered_spans()
    test_support()
    test_combined_supports()
    test_quadratics()
    test_witness_payloads()
    print("Ordered joins, filtered spans, support aggregation, rank bounds, and witness recovery passed.")
