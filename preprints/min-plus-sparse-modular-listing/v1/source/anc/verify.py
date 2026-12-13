"""Min-plus products via sparse modular listing. Numerical certificate.

Run python3 anc/verify.py from the article directory using Python 3.10+
with assertions enabled. No third-party packages or network access are used.

The sibling file parameters.json stores the exact witnesses in four tables.
    root       Bit masks and masses, projections and barycenter choices.
    single     Successive right endpoints and selected chart families.
    families   Local dimensions, knots and schedules for the next levels.
    profiles   Measured intervals and the four types of exchange strips.

All rate comparisons are rational. Decimal arithmetic proposes a grid point
for each power of two, and integer powers certify it. Floats only print
results. The final section also tests five identities on finite instances.
"""
import json
from collections import Counter, defaultdict, deque
from decimal import Decimal, localcontext, ROUND_CEILING
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product
from math import comb, isqrt, lcm, prod
from pathlib import Path


# 1. Rational bounds and moments

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled.")


def unique_pairs(pairs):
    obj = dict(pairs)
    assert len(obj) == len(pairs), "duplicate JSON key"
    return obj


def invalid_constant(value):
    raise ValueError("Expected a finite rational, got " + value)


with Path(__file__).with_name("parameters.json").open(encoding="utf-8") as stream:
    DATA = json.load(stream, parse_float=str, parse_constant=invalid_constant,
                     object_pairs_hook=unique_pairs)
assert set(DATA) == {"root", "single", "families", "profiles"}
ROOT, CHARTS, PROFILES = (DATA[k] for k in ("root", "families", "profiles"))
P = Q(ROOT["order"])
CUT = Q(ROOT["stable_cut"])
C = 1 - CUT
J = CUT / C
NU = Q(".0065")
HALF = Q(1, 2)
SINGLE = Q("2.85429")
MEASURED = Q("2.85485")
assert P == Q(".31801111") and CUT == Q(".0031")
assert C * Q(".319") < P < C * Q(".34")


def fields(row, names):
    return tuple(Q(row[k]) for k in names.split())


def positive(*values):
    assert values and all(isinstance(v, (int, Q)) for v in values)
    assert min(values) > 0, ("nonpositive margin", min(values))


def phi(l, w, c):
    """Excess in the shortest-middle cone."""
    assert 0 < w <= min(l, c)
    return max(Q(), w * (l + c) - l * c) ** 2 / (4 * l * w * c)


def mm(*axes):
    l, c, w = sorted(map(Q, axes), reverse=True)
    return l + c + phi(l, w, c)


def stages(t):
    rates = [P * 2 ** j / (2 ** t - 1) for j in reversed(range(t))]
    assert sum(rates) == P and min(rates) > 0
    cost = P / (1 - Q(1, 2 ** t))
    for j, rate in enumerate(rates):
        assert sum(rates[:j+1]) + rate == cost
    return cost, max(rates)


# For 1 <= v <= 2, the positive power series with z=(v-1)/(v+1)
# bounds ln(v) from below. Use the geometric remainder only for ln(2).
GRID = 1 << 110
TAIL = 61
a = sum(2 * Q(1, 3) ** i / i for i in range(1, TAIL, 2))
LN2_UP = a + 2 * Q(1, 3) ** TAIL / (TAIL * (1 - Q(1, 9)))


@cache
def log_lower(x):
    assert x > 0
    u, v = x.numerator, x.denominator
    k = u.bit_length() - v.bit_length()
    if k < 0:
        u <<= -k
    else:
        v <<= k
    if u < v:
        u *= 2
        k -= 1
    assert v <= u < 2 * v
    term = GRID * (u - v) // (u + v)
    square = term * term // GRID
    total = 0
    for i in range(1, TAIL, 2):
        total += term // i
        term = term * square // GRID
    return k + Q((2 * total) // LN2_UP, GRID)


def nlog(x):
    """Lower bound on -log2(x), including x > 1."""
    assert isinstance(x, (int, Q)) and x > 0
    return log_lower(Q(1) / x)


@cache
def bias(t):
    """Decimal proposes a grid point. Integer powers certify the enclosure."""
    assert isinstance(t, (int, Q)) and 0 <= t <= 2
    n, d = t.numerator, t.denominator
    with localcontext() as ctx:
        ctx.prec = 70
        proposal = Decimal(GRID) * Decimal(2) ** (-Decimal(n) / d)
        b = int(proposal.to_integral_value(rounding=ROUND_CEILING))
    assert 0 < b <= GRID and ((b - 1) ** d << n) < GRID ** d <= (b ** d << n)
    return Q(b, GRID)


@cache
def cross(m, f, z=None, t=1, extra=Q()):
    """A uniform permutation, possibly with extra shared target positions."""
    positive(m, f)
    if t == 0:
        return Q()
    b = bias(t)
    if z is None:
        assert extra == 0
        delta = (m - f) ** 2 + 4 * m * f / b
        z = (f - m + Q(isqrt(int(delta * GRID ** 2)), GRID)) / (2 * m)
    positive(z)
    full = m + f + extra
    return (f * nlog(f / full) + (m + extra) * nlog((m + extra) / full)
            + m * nlog(1 + b * z) + (f + extra) * nlog(1 + z) + f * nlog(1 / z))


@cache
def cycle_coefficients(t, q):
    """Run counts in a prime cycle, including the identity shift."""
    assert q == 23
    b = bias(t)
    poly = [Q(1)]
    for i in range(1, q):
        counts = [Q(q, j) * comb(i - 1, j - 1) * comb(q - i - 1, j - 1)
                  for j in range(1, min(i, q - i) + 1)]
        assert sum(counts) == comb(q, i) and all(v.denominator == 1 for v in counts)
        poly.append((sum(counts) + (q - 1) *
                     sum(v * b ** j for j, v in enumerate(counts, 1))) / q)
    return poly + [Q(1)]


def same(m, f, z, t, q):
    positive(m, f, z)
    poly = sum(v * z ** j for j, v in enumerate(cycle_coefficients(t, q)))
    return (m * nlog(m / (m + f)) + f * nlog(f / (m + f))
            + (m + f) / q * nlog(poly) + f * nlog(1 / z))


@cache
def histogram(receiver, donor, common):
    laws = Counter()
    for a in range(1, 2 if common else 13):
        for b in range(13):
            image = sum(1 << ((a * j + b) % 13) for j in range(13) if donor >> j & 1)
            laws[(image & ~receiver).bit_count()] += 1
    assert sum(laws.values()) == (13 if common else 156)
    return laws


@cache
def theta(r, s, common, power):
    counts = histogram(r, s, common)
    return sum(n * bias(power) ** k for k, n in counts.items()) / sum(counts.values())


def section(point, side):
    rows = [(r, Q(m)) for r, m in point["quota"][side]]
    assert rows and all(type(r) is int and 0 < r < 8191 and m > 0 for r, m in rows)
    total = sum(m for r, m in rows)
    source = sum(r.bit_count() * m for r, m in rows)
    target = 13 * total - source
    free = total * nlog((1 + 12 * Q(1, 2) ** 12) / 13)

    @cache
    def score(t, different):
        if not different:
            return sum(m * nlog(theta(r, r, True, t)) for r, m in rows)
        tilt = list(map(Q, point["weights"][str(t)][side]))
        assert len(rows) == len(tilt) and min(tilt) > 0
        value = Q()
        for i, (r, m) in enumerate(rows):
            avg = sum(n * tilt[j] * theta(r, s, False, t)
                      for j, (s, n) in enumerate(rows)) / (total * tilt[i])
            value += m * nlog(avg)
        return value

    return (target, source, free), score


def populations(point, powers, rho, scale, x):
    """The six directed classes, before degree and terminal charges."""
    k, y, t, z, xf, vy, vt = x
    h = k - y - t
    _, fixed = section(point, "f")
    _, omitted = section(point, "o")
    assert len(powers) == 6
    labels = ("SN", "DN", "SK", "DK", "DS", "DD")
    for name, penalty, power in zip(labels, (h, h + t, z, z + t, k - t, k), powers):
        assert 0 < power <= 1
        pure = name.endswith("K")
        value = min(omitted(power, False), rho if pure else rho + xf)
        if name in ("DN", "DK", "DS", "DD"):
            projection = {"DN": vt, "DK": vt, "DS": vy, "DD": vy + vt}[name]
            value = min(omitted(power, True), value + projection)
        if not pure:
            value += fixed(power, name in ("DS", "DD"))
        yield name, penalty, power, scale * value


# 2. Simplex certificates (Appendix B)

CYC = ((0, 1, 2), (1, 2, 0), (2, 0, 1))
PAIRS = tuple(combinations(range(3), 2))
ORIGIN = ((1, 0, 0), (0, 1, 0), (0, 0, 1))


@cache
def keys(d):
    return tuple((i, j, d - i - j) for i in range(d + 1) for j in range(d - i + 1))


class Form(dict):
    """A sparse homogeneous polynomial in three variables, integral coefficients."""

    def __add__(self, other):
        out = Form(self)
        for key, v in other.items():
            out[key] = out.get(key, 0) + v
        return out

    def __sub__(self, other):
        return self + (-1) * other

    def __mul__(self, other):
        if type(other) is int:
            return Form({k: v * other for k, v in self.items()})
        out = Form()
        for (a, b, c), u in self.items():
            for (d, e, f), v in other.items():
                key = a + d, b + e, c + f
                out[key] = out.get(key, 0) + u * v
        return out

    __rmul__ = __mul__

    def vector(self, degree):
        assert all(sum(k) == degree and type(v) is int for k, v in self.items())
        return tuple(self.get(k, 0) for k in keys(degree))


def dot(x, y):
    assert len(x) == len(y) == 3
    return x[0] * y[0] + x[1] * y[1] + x[2] * y[2]


@cache
def basis():
    z = [Form({k: 1}) for k in ORIGIN]
    total = z[0] + z[1] + z[2]
    delta = prod(total - x for x in z)
    sides = [x * (total - x) * total for x in z]
    e = 2 * prod(z)
    t = [2 * x - e for x in sides]
    r = [(z[j] + z[k]) * total - z[j] * z[k] for i, j, k in CYC]
    assert all(not any((t[i] - 2 * z[i] * r[i]).values()) for i in range(3))
    # Divide the polynomial test by the common positive factor 8 z0 z1 z2.
    # The two mass terms below are the remaining coefficients of m_j m_k, m_i².
    r3 = prod(r)
    pair = [r3 * (v * v + e * e) for v in t]
    diag = [z[j] * z[k] * t[j] * t[k] * r[j] * r[k] for i, j, k in CYC]
    return delta, sides, r3, pair, diag


def pack(values):
    values = tuple(map(Q, values))
    den = lcm(*(q.denominator for q in values))
    return tuple(int(q * den) for q in values)


def polynomials(params, masses):
    l, w, t, p, q, price, c = pack((*params, 1))
    assert min(l, w, t, q, p) > 0 and w >= p and l >= q
    assert price >= max(l + w, l + c, w + c)
    d, sides, r3, pair, diag = basis()
    dense = price * d - dot((c, w, l), sides)
    j = price * d - dot((c, w - p, l - q), sides)
    left = 4 * r3 * j * j
    forms = []
    for m in masses:
        a = pack(m)
        assert len(a) == 3 and min(a) > 0
        cross = [a[j] * a[k] for i, j, k in CYC]
        factor = sum(v * v * u for v, u in zip((t, q, p), cross))
        right = dot(cross, pair) + dot([v * v for v in a], diag)
        forms.append((sum(a) * prod(a) * left - factor * right).vector(12))
    return dense.vector(3), j.vector(3), *forms


@cache
def substitution(d, i, j):
    # Bisect i--j, replacing vertex j by its midpoint with i.
    # Substitute (2u_i+u_j, u_j, 2u_k) in the corresponding slots.
    index = {k: n for n, k in enumerate(keys(d))}
    output = [[] for k in index]
    for powers, n in index.items():
        for r in range(powers[i] + 1):
            q = list(powers)
            q[i] -= r
            q[j] += r
            multiplier = comb(powers[i], r) << (d - powers[j] - r)
            output[index[tuple(q)]].append((n, multiplier))
    return output


def restrict(coeffs, i, j):
    for index, v in enumerate(coeffs):
        rule = substitution(3 if index < 2 else 12, i, j)
        yield tuple(sum(v[k] * b for k, b in row) for row in rule)


def certify(params, masses):
    """Cover the entire simplex. Only a coefficient test can accept a leaf."""
    leaves = [0] * (1 + len(masses))
    stack = [(polynomials(params, masses), ORIGIN, 0)]
    depth = 0
    while stack:
        forms, tri, d = stack.pop()
        depth = max(depth, d)
        if min(forms[0]) >= 0:
            leaves[0] += 1
            continue
        if min(forms[1]) >= 0:
            hit = next((i for i, v in enumerate(forms[2:], 1) if min(v) >= 0), None)
            if hit is not None:
                leaves[hit] += 1
                continue
        assert d < 32, ("unresolved simplex cell", tri)
        i, j = max(PAIRS, key=lambda uv: sum((x - y) ** 2
                   for x, y in zip(tri[uv[0]], tri[uv[1]])))
        for a, b in ((i, j), (j, i)):
            child = tuple(tuple(x + y for x, y in zip(row, tri[a])) if k == b
                          else tuple(2 * x for x in row) for k, row in enumerate(tri))
            stack.append((tuple(restrict(forms, a, b)), child, d + 1))
    return leaves, depth


def barycenter(l, w, r, m, d, data):
    """All dimensions normalized so that the column rate is one."""
    assert 0 < d < min(r, m) and r <= l and m <= w <= min(l, 1)
    cap = Q(data["price"])
    params = l, w, (r + m - d) / 2, m / 2, (r + d) / 2, cap
    leaves, depth = certify(params, data["masses"])
    return cap, sum(leaves), depth


# 3. Local chart families (Appendix A)

H = 3 + J - NU
chart_counts = Counter()


def under(budget, *rates):
    positive(*(budget - rate for rate in rates))


def arrays(budget, base, l, w, c):
    under(budget, base + l + c, base + l + w, base + w + c)


def transpose(x, g, w, source, tag, share, cut, goal, row):
    """Transposed terminal, including both degree extremes and true repetitions."""
    k, m, f, p, *args = map(Q, row)
    zf, zo = args if args else (None, None)
    X, T = x + share, 1 - x - tag - g
    score = cross(m, f, zf) + cross(T - m, p, zo)
    group = H - source - tag + share
    positive(m, f, p, k, T - m, T - score, score, w - X,
             1 - NU + share - w - k - p - f, 1 - g - w - tag, T - w + X - k,
             1 - NU + share - k - 2*w + X, 1 + J - source - cut - tag - 2*w)
    under(group - goal, 2 - NU - tag + cut + share + 2*k, 2 + J - source - tag + 2*k,
          2 + J + w + 2*k, 2 + cut + 2*k, x + cut + g + 3*k, 2 + J + w + k,
          2 + J - source - tag + w + 2*k, 2 + J - NU - source - tag + share + w + 2*k,
          2 + J - source - g + 2*w, group - w, 2 + J + 2*k)
    if tag:
        under(group - goal, 2 + J + 2*w, 2 + J + 2*w - tag, 2 + J + w)
    else:
        under(group - goal, 2 - NU + cut + share - x + w + 2*k,
              2 - NU + cut + share + w + k)
    for lam, eta in product((Q(), w - X), (Q(), g)):
        factor = 1 - lam / T
        assert 0 < factor <= 1
        L = T - lam + factor*(p - m)
        W = w - X - lam + factor*p + k
        B = 1 - NU + share - w + lam - k + factor*(m - p)
        C = 1 + J - source - cut - g + eta
        R = x + cut + g - eta
        positive(B, W, L - W, C - W, 1 - NU + share - w + lam - k - factor*(f + p))
        assert R + B + w + L + C == group - g - k
        assert R + T - lam + 1 - NU + share - w + lam == 2 - NU + share + cut - eta - w - tag
        requests = 2 + J - source - tag - lam
        assert requests + 1 - NU + share - w + lam == group - w
        assert requests + 1 - NU - x + k - factor*score == group - X - lam + k - factor*score
        assert requests + 1 - NU + share + lam + k - w == group + k - w
        arrays(group - goal, R + B + w, L, W, C)
        positive(g + k - phi(L, W, C) - goal, w - k - goal,
                 X + lam + factor*score - k - goal)
        chart_counts["terminal corners"] += 1


def small(data):
    """Prime 13. Both degree endpoints use the same six populations."""
    w, nu = fields(data, "order nu")
    assert nu == NU and Q(data.get("cut", ".0031")) == Q(".0031")
    assert Q(data.get("alpha", 0)) == 0
    powers = tuple(map(Q, data["powers"]))
    assert len(powers) == 6 and all(HALF <= p <= 1 for p in powers)
    points = []
    for row in data["points"]:
        x, beta, k, y, t, z, rho, xf, vy, vt, b = fields(row, "tau beta k y t z rho xf vy vt b")
        assert 0 <= x < w and 0 < b < w/2 and beta > 0
        points.append((x, beta))
        h, f = k - y - t, k - y - t - z
        T, C, goal = 1 - x - t, 1 - nu - x, beta + x/2
        (mf, pf, If), _ = section(row, "f")
        (mo, po, Io), _ = section(row, "o")
        R, M, D = mo + po - rho, po + xf + vy, po - rho - vt
        L, W = T + po - mf - z, w + po + k - z - t
        end = Q(row.get("rho_w", rho))
        positive(T - mf - mo, 1 + J - w - y - pf - po, T - w - k + z + t,
                 f, y, t, z, rho, xf, vy, vt, D, R - D, M - D, L - R, W - M, L - W, C - W,
                 1 - nu - w - Q(".34"), 1 - t - 2*w, 1 + J - y - t - 2*w, 1 - x - w,
                 Io - max(rho, end), Q(".09") - y, Q(".04") - t, w - k - goal)
        if "static" in row:
            assert end > rho
            proof = row["static"]
        else:
            assert end == rho
            bins = mf - po + 1 + J - w - k + z + t
            rank = H - goal - x - bins - w - Q(".00001")
            proof = {"price": rank/C, "masses": data["masses"]}
        rank, leaves, depth = barycenter(L/C, W/C, R/C, M/C, D/C, proof)
        chart_counts["local simplex leaves"] += leaves
        rank *= C
        assert rank >= max(L + W - D, L + C, W + C)
        under(H - goal, 2 + J + w + t, 2 + J + k + y + t, 2*y + h + 2*t,
              2 + w + y + t, 3*y + h + 6*t, 2 + J + 2*w + t, 2*(y + t) + k,
              2 + k + w + t, 2 + J + k + w, 2 + J + k + y + t + w, 2 + J + 2*k + y + t,
              2 + J + w + (1 - x)/4, x + 2*(mf + pf) + y + f, x + mo + po + end + xf + vy + vt,
              x + mo + po + z, x + mf + pf + f, x + 2*(y + t) + 2*k, 2 + J - w + k + end + vt,
              2 + J + k + w + vy + vt, 2 + J + 2*k + y + t + end)
        for eta, r in ((Q(), rho), (w, end)):
            a = 1 - eta/T
            assert 0 < a <= 1
            bins = a*(mf - po) + 1 + J - w + eta - k + z + t
            l = T - eta + a*(po - mf) - z
            v = w - eta + a*po + k - z - t
            assert x + bins + w + l + C == H - x - k
            assert l == a*L - (1 - a)*z and v - a*M == w - eta + y - a*vy + f - a*xf
            positive(bins, v, l - v, C - v, a*If - f, a*pf - f, a*r - z, po - r - vt,
                     f - a*xf, y - a*vy, t - a*vt, l - a*(mo + po - r), v - a*M)
            arrays(H - goal, x + bins + w, l, v, C)
            price = rank if not eta else l + C + phi(l, v, C)
            under(H - goal, x + bins + w + price)
            for _, penalty, power, value in populations(row, powers, r, a, (k, y, t, z, xf, vy, vt)):
                positive(T*a - value, (2 - 2*power)*b + power*eta + value - penalty - goal)
            chart_counts["second endpoints"] += 1
        # After the terminal cut direct lookup gives g >= b+g/2.
        cut = Q(row.get("g", w))
        assert 2*b < cut <= w and len(row["terminal"]) == 2
        for g, terminal in zip((0, cut), row["terminal"]):
            transpose(x, Q(g), w, y, t, Q(), Q(), b + Q(g)/2, terminal)
    return w, points


def deeper(data, obj, share, cut, mid):
    """Transposed layer four and same-direction layer three on one chart."""
    w, lo, hi = fields(data, "w lo hi")
    cap, bound = fields(data, "ymax ymax4" if mid else "cap v4")
    loss4 = Q(obj["loss4"])
    assert 0 < cap < bound and 0 < loss4 < w/2
    assert 0 <= cut < lo and 0 <= share < w - hi and bound + cut < 1 + J - 2*w
    seen = set()
    for row in obj["trans"]:
        x, g = fields(row, "x g")
        assert (x, g) not in seen
        seen.add((x, g))
        transpose(x, g, w, bound, Q(), share, cut, (w + g)/2 - loss4, fields(row, "k m f p zf zo"))
    assert seen == set(product((lo, hi), (Q(), w)))
    if mid:
        h, t, loss0 = fields(data, "hinge angle loss")
        assert 0 < h < (w + lo)/2 and 0 < t < 1 and loss4 < loss0 < lo
        grid = [Q(), h]
        lines = [(loss0, Q()), (loss0 + t*h, t)]
    else:
        grid = list(map(Q, obj["gs"]))
        lines = [tuple(map(Q, row)) for row in obj["lines"]]
    assert grid[0] == 0 and grid[-1] < (w + lo + share)/2
    assert all(a < b for a, b in zip(grid, grid[1:]))
    assert lines[0][1] == 0 and all(0 < b < w/2 and 0 <= t <= 1 for b, t in lines)

    def loss(g):
        return max(b - t*g for b, t in lines)

    assert loss(grid[-1]) == lines[0][0]
    for a, b in zip(grid, grid[1:]):
        assert any(c - t*a == loss(a) and c - t*b == loss(b) for c, t in lines)
    group = H + share - cap
    seen = set()
    for row in obj["same"]:
        x, g, m, p, f, k, zf, zo = fields(row, "x g m p f k zf zo")
        assert (x, g) not in seen
        seen.add((x, g))
        T, C, X = 1 - x - g, 1 - NU - x, x + share
        goal = (w + X)/2 - loss(g)
        score = cross(m, f, zf, HALF) + cross(T - m, p, zo, HALF)
        positive(m, p, f, k, T - m, 1 + J - cap - cut - w - k - p - f, w - g,
                 T - w + g - k, 1 + J - cap - cut - 2*w, C, 1 - x - w - k, T - 2*score,
                 1 - x - w, bound - cap - k, score, x + J - cap - cut,
                 2 + J - cap - 2*w - g, 2 + J - cap - k - 2*w + X)
        under(group - goal, 2 + J + k, 2 + J + 2*k, 2 + J + w, 2 + J, 2 + J + w + k,
              2 + J + w + T/4, 2 - NU - x + cut + 2*w, x + cut + g + 3*k, group - w,
              2 + J + w + 2*k, 2 + J - cap - k + 2*w, 2 - NU - x + cut + w,
              2 + J + w + (1 - x)/4, 2 - NU + share + cut + w + 2*k,
              2 + J + 2*w, 2 - NU + share + cut + 2*k)
        for zeta, eta in product((Q(), w - g), (Q(), g)):
            a = 1 - zeta/T
            L, W = T - zeta + a*(p - m), w - g - zeta + a*p + k
            R = x + cut + g - eta
            addr = 1 + J - cap - cut - w + eta + zeta
            B = addr + a*(m - p) - k
            assert 0 < a <= 1
            assert R + B + w + L + C == group - X - k
            assert addr + 2 - NU + share + cut - eta - zeta == group - w
            assert R + T - zeta + addr - k == 2 + J - cap - k - w
            positive(B, W, L - W, C - W, addr - k - a*(f + p))
            arrays(group - goal, R + B + w, L, W, C)
            positive(X + k - phi(L, W, C) - goal, w - k - goal,
                     (w + g + zeta)/2 - loss4 + a*score - k - goal)
            chart_counts["third corners"] += 1
    assert seen == {(x, g) for x in (lo, hi) for g in grid + [(w + x + share)/2]}
    return lines


def intermediate(data):
    w, nu, cut, lo, hi, cap, loss4, loss, h, t = fields(
        data, "w nu cut lo hi ymax loss4 loss hinge angle")
    assert data["q"] == 23 and nu == NU and cut == Q(".0031") and 0 < lo < hi < w
    deeper(data, data, Q(), Q(), True)
    points = []
    for row in data["second"]:
        x, beta, y, m, f, p, v, z, r, rw, zf, zo, zs, zh = fields(
            row, "x beta y m f p v z rho rho_w zf zo zs zh")
        points.append((x, beta))
        k, T, C, goal = y + z, 1 - x, 1 - nu - x, beta + x/2
        R, M, D = T - m + p - r, p + v, p - r
        L, W = T - m + p - z, w + p + y
        free = (T - m + p)/23 * nlog((1 + 22*HALF**22)/23)
        positive(T - m, m, f, p, z, y, v, r, rw, 1 + J - w - y - p - f, T - w - y,
                 1 - nu - w - Q(".34"), 1 - 2*w, 1 + J - y - 2*w, 2 + J - y - 2*w + x,
                 y - v, cap - y, R - D, M - D, D, free - r, free - rw)
        rank, leaves, _ = barycenter(L/C, W/C, R/C, M/C, D/C, row["static"])
        chart_counts["local simplex leaves"] += leaves
        for e, rho in ((Q(), r), (w, rw)):
            a = 1 - e/T
            sk = min(rho, same(T - m, p, zs, t, 23))
            dp = cross(m, f, zf, HALF) + min(cross(T - m, p, zo, HALF),
                                               v + min(rho, same(T - m, p, zh, HALF, 23)))
            assert 0 < a <= 1
            B = 1 + J - w + e - y + a*(m - p)
            l, width = T - e + a*(p - m) - z, w - e + a*p + y
            assert x + B + w + l + C == H - x - k
            positive(B, l - width, C - width, width, a*rho - z, y - a*v,
                     1 + J - w + e - y - a*(p + f), sk, dp)
            price = rank*C if e == 0 else l + C + phi(l, width, C)
            under(H - goal, x + B + w + price)
            arrays(H - goal, x + B + w, l, width, C)
            intercept = (w + x)/2 - loss
            positive(w - k - goal, w/2 - loss4 + e/2 + a*dp - k - goal,
                     intercept - z - goal, intercept - t*h + t*e + a*sk - z - goal)
            chart_counts["second endpoints"] += 1
        rho = max(r, rw)
        under(H - goal, 2 + J + w, 2 + J + k + y, 2*y + z, 2 + w + y, 3*y + z,
              2 + J + 2*w, 2*y + k, 2 + k + w, 2 + J + k + w, 2 + J + k + y + w,
              2 + J + 2*k + y, 2 + J + w + (1 - x)/4, x + 2*(m + f) + y,
              x + T - m + p + rho + v, x + T - m + p + z, x + m + f, x + 2*y + 2*k,
              2 + J - w + k + rho, 2 + J + k + w + v, 2 + J + 2*k + y + rho, H - w)
    assert points[0][0] == lo and points[-1][0] == hi
    return w, points


def large(data):
    w, nu, h, S, cap, lo, hi = fields(data, "w nu h S cap lo hi")
    assert Q(".20") <= lo < hi < w and nu == NU
    if "group" in data:
        assert 0 < h < cap and S > 0
    else:
        assert h == S == 0
    one = deeper(data, data["single"], Q(), Q(), False)
    if h:
        many = deeper(data, data["group"], h, S, False)
    points = []
    for row in data["second"]:
        x, beta, k, m, f = fields(row, "x beta k m f")
        points.append((x, beta))
        C, T, goal = 1 - nu - x, 1 - x, x/2 + beta
        positive(k - h, m, f, cap - k, 1 + J - w - k - f - S, T - m - w,
                 1 - nu - w - Q(".34"), T - w, 1 - 2*w - m, 1 + J - k - 2*w - S,
                 w - k - goal, x - S, J - k + x - S)
        under(H - goal, 2 + J + w, 2 + J + 2*k + w, 2 + J + 2*w, 2 + J + w + T/4,
              2 + J + k + w, 2 + J + 2*k, 2 + 2*k + w, 3*k + x, H - w, 2 + J + 2*k + S)
        for e in (Q(), w):
            L, W, B = T - e - m, w - e + k, 1 + J - w + e + m - k
            assert x + B + w + L + C == H - x - k
            positive(L, W, B, L - W, C - W, x + k - phi(L, W, C) - goal)
            arrays(H - goal, x + B + w, L, W, C)
            chart_counts["second endpoints"] += 1
        if h:
            cases = [(S, Q(), h, one, row["weights"][0]), (f, h, k, many, row["weights"][1])]
        else:
            cases = [(f, Q(), k, one, row["weights"])]
        for b, share, penalty, lines, weights in cases:
            assert len(weights) == len(lines)
            for (loss, power), arg in zip(lines, weights):
                score = cross(m, b, Q(arg), power, S if share else Q())
                positive((w + x + share)/2 - loss + score - penalty - goal)
    assert points[0][0] == lo and points[-1][0] == hi
    return w, points


def verify_charts():
    offers = {}
    for name, data in CHARTS.items():
        try:
            if "points" in data:
                w, knots = small(data)
            elif "q" in data:
                w, knots = intermediate(data)
            else:
                w, knots = large(data)
            assert 0 < w <= Q(".319") and len(knots) >= 2
            assert all(0 <= a < b < w for (a, _), (b, _) in zip(knots, knots[1:]))
            offers[name] = w, knots
        except AssertionError as exc:
            raise AssertionError(name, *exc.args) from exc
    assert len(offers) == 15 and sum(len(knots) for _, knots in offers.values()) == 102
    print("Verified", len(offers), "families", dict(chart_counts), flush=True)
    return offers


# 4. Single-chart listing (Appendix A)

def verify_single(offers):
    k, v, s, z, rho, pb, pa, xf = fields(ROOT, "k v s k0 rho pb pa xf")
    (mf, pf, If), _ = section(ROOT, "f")
    (mo, po, Io), _ = section(ROOT, "o")
    nu = (v - CUT) / C
    f = k - v - s - z
    order, end = Q(".319"), Q(".3116")
    positive(k, v, s, z, rho, pb, pa, xf, f, v - CUT, CUT - s, s - pb,
             1 - s - mf - mo, 1 - P - v - pf - po, 1 - CUT - C*end,
             1 - v - P - C*end, 1 - v - P - po, 1 - CUT - po, v + P - CUT,
             If - f, Io - rho, rho - z, pf - f, v - pa, f + v - xf - pa,
             1 - nu - order - Q(".34"), 1 - v - P - max(P, C*order) - Q(".34"))
    assert 0 < nu <= NU and CUT - s + C*(3 + J - nu) == 3 - v - s

    # Original addresses and reverse incidence deficit.
    B, L, W = mf + 1 - P - po - k + z + s, 1 - s - mf + po - z, P + po + v + f
    R, M, D = mo + po - rho, po + pa + xf, po - rho - pb
    assert B + P + L == 2 - k
    positive(B, L - W, 1 - W, L - R, W - M, R - po, R - mo - pb, D,
             2 - rho - pa - pb - xf - mo - po)
    rank, leaves, depth = barycenter(L, W, R, M, D, ROOT["static"])
    costs = {"incidence products": B + P + rank, "signed visits": 3 - P + k}
    print("Primary simplex", leaves, "leaves, depth", depth)
    print("B, L, W, P*", *(f"{float(q):.15f}" for q in (B, L, W, rank)))

    # Frame selection, orbit tables, full coefficient arrays, preparations,
    # subscriptions, degree tables, exposure of phases, and inverse lists.
    shared = Q(9, 4) + order
    aux = [
        Q(9, 4) + P + 2*CUT - s, shared, B + P + L + W, B + P + W + 1,
        B + P + L + 1, 2 + k + v + s, 2 - P + k, mf + pf + f, mo + po + z,
        2 + k + v + s + order, 3 - P, 2 + P, 2*(v + s) + k,
        2*CUT - s + C*shared + k + v + s, 2 + k + P + 2*CUT - s,
        2 + k + 2*CUT - s, k + v + s + max(v, s, pa, xf, z, f),
        Q(9, 4) + P, z + s + max(v, s), 2 + k + v + s + P,
        B + P + L + W - po + rho + pb, mo + po + rho + pb + pa + xf,
        2 - P + k + rho + pb, 2*(v + s) + k + rho + pa + pb + xf,
    ]
    costs["setup and recovery"] = max(aux)
    powers = tuple(map(Q, (".702", ".702", ".484", ".484", ".702", ".702")))
    lines = {}
    for name, penalty, t, score in populations(ROOT, powers, rho, 1, (k, v, s, z, xf, pa, pb)):
        # Round only the saving intercept down. The slope stays exact.
        intercept = Q(((score - penalty)*10**9).__floor__(), 10**9)
        slope = C*(Q(1, 2) - t)
        assert intercept <= score - penalty and slope + C/2 >= 0
        lines[name] = intercept, slope
        print(name, "intercept", f"{float(intercept):.9f}", "slope", f"{float(slope):.9f}")
    assert len(lines) == 6

    # Each region uses a single family. Split at every internal knot.
    left, tests = Q(), []
    for stop, name in DATA["single"]:
        right = Q(stop)
        w, points = offers[name]
        assert points[0][0] <= left < right <= points[-1][0] and C*w < P
        for (a, va), (b, vb) in zip(points, points[1:]):
            lo, hi = max(a, left), min(b, right)
            if lo >= hi:
                continue
            assert lo == left
            for x in (lo, hi):
                beta = va + (x - a)*(vb - va)/(b - a)
                for tag, (intercept, slope) in lines.items():
                    tests.append((3 - C*beta - intercept - slope*x, name, tag, x))
            left = hi
        assert left == right
    assert left == end
    costs["corrections"], family, tag, x = max(tests)
    costs["direct tail"] = max(3 - a - (b + C/2)*end for a, b in lines.values())
    print(len(tests), "endpoint tests on", len(tests)//12, "affine pieces")
    print("Largest correction in", family, tag, "at", x)
    for label, cost in costs.items():
        print(label, cost, f"({float(cost):.15f})")
    # Numerical bounds quoted in Appendix F, before any display rounding.
    assert leaves == 399 and len(tests) == 56 * 2 * 6
    assert costs["incidence products"] == Q(570857, 200000) == max(costs.values())
    assert costs["signed visits"] < Q("2.854025")
    assert costs["corrections"] < Q("2.854271")
    assert costs["direct tail"] < Q("2.854144")
    assert costs["setup and recovery"] < Q("2.827965")
    assert max(costs.values()) < SINGLE
    return costs


# 5. Simultaneous listing (Appendix D)

SCALE, excess = C, phi
p, e, delta = P, Q(".095"), 3 - MEASURED
rates, profile_counts = {}, Counter()


def put(key, cost):
    assert isinstance(cost, Q) and key not in rates and cost < MEASURED, (key, cost)
    rates[key] = cost


@cache
def masks(size):
    """Exhaust the minimizing family. Complementation keeps the shift law."""
    d = min(size, 13 - size)
    best, chosen = None, []
    for values in combinations(range(13), d):
        mask = sum(1 << i for i in values)
        law = [(mask & ~(((mask << j) | (mask >> (13 - j))) & 8191)).bit_count()
               for j in range(13)]
        value = sum(1 << (d - count) for count in law)
        if best is None or value < best:
            best, chosen = value, []
        if value == best:
            chosen.append((mask if d == size else mask ^ 8191, law))
    assert chosen
    return [a for a, law in chosen], Counter(j for a, law in chosen for j in law)


@cache
def distances(i, j):
    return Counter((a ^ b).bit_count() for a in masks(i)[0] for b in masks(j)[0])


def average(table, t):
    q = bias(t)
    return sum(mass * q**j for j, mass in table.items()) / sum(table.values())


@cache
def kernel(i, j, power):
    return average(distances(i, j), power / 2)


def measures(amounts, sizes, power):
    entries = {i: m/i for m, i in zip(amounts, sizes) if m}
    total = sum(entries.values())
    assert total > 0 and 0 < power <= 2
    fixed = sum(m * nlog(average(masks(i)[1], power)) for i, m in entries.items())
    tilt = {}
    for i in entries:
        u = kernel(i, i, power)
        tilt[i] = Q(isqrt((u.numerator << 144)//u.denominator), 1 << 72)
        assert tilt[i] > 0
    different = Q()
    for i, m in entries.items():
        avg = sum(v * kernel(i, j, power) / tilt[j] for j, v in entries.items())
        different += m * nlog(tilt[i] * avg / total)
    return fixed, different


def first_beta(m, f):
    return cross(m, f, t=Q(3, 4)) * 4 / 3


def guard(name, *args):
    assert all(isinstance(x, (Q, int)) for x in args)
    assert args and min(args) > 0, (name, min(args))


def terminal(mid=False):
    # X includes the shared tags. Use numerical and row rates
    # after restoring every target subdivision of one rectangle.
    m, f = Q('.235'), Q('.50')
    if mid:
        m = Q('.26')
    tiny = Q('.0000001')
    gain = cross(m, f)
    assert gain > Q('.15749' if mid else '.142')

    def choices(a, b):
        return Q(a), Q(b)

    if mid:
        box = (choices('.162', '.190'), [Q('.314')], [Q()], choices('0', '.176'), (Q(), NU), [Q()])
    else:
        box = (choices('.177', '.302'), choices('.317', '.319'), choices('0', '.176'),
             choices('0', '.118'), (Q(), NU), choices('0', '.021'))
    for x, w, D, U, nu, h in product(*box):
        X = x + h
        # For actual x, X<w is checked in check_fold. Every affine
        # corner guard below can use the larger box without this guard.
        F = 3 + J - nu - U + h
        for g in (Q(), w):
            k = (w - g)/2 + tiny
            T = 1 - x - g
            save = (w + g)/2 - tiny
            guard('trans.guard', 1 - g - w, 1 - nu + h - k - 2*w + X, 1 + J - U - D - 2*w,
                  T - w + X - k, T - w + X - m, 1 - nu + h - w - k - f)
            vals = [2 - nu + D + h + 2*k, 2 + J - U + 2*k, 2 + J + w + 2*k, 2 + D + 2*k,
                     x + D + g + 3*k, 2 + J + w + k, 2 + J - U + w + 2*k, 2 + J - nu + h - U + w + 2*k,
                     2 + J - U - g + 2*w, F - w, 2 - nu + D + h - x + w + 2*k, 2 - nu + D + h + w + k]
            guard('trans.setup', F - save - max(vals))
            # Check zero-excess with h=0 even when the larger box
            # would admit X>w. Raising h only decreases W.
            for sigma in (Q(), g):
                R0 = x + D + sigma
                C = 1 + J - U - D - sigma
                L = T - m
                W = w - x + k
                guard('trans.MM', L - W, C - W, L*C - W*(L + C))
                for lam in (Q(), w - X):
                    B = 1 - nu + h - w + lam - k + m
                    W0 = W - h - lam
                    assert R0 + B + w + L - lam + C == F - g - k
                    # Use both affine endpoint formulas even on the enlarged
                    # box. Actual X<w and lam<=w-X imply W0>=k>0.
                    guard('trans.legs', B, L - lam - W0, C - W0,
                          1 - nu + h - w + lam - k - f)
                    assert W0 == w - X - lam + k
                    assert (L - lam)*C >= W0*(L - lam + C)
                    assert min(X + lam + gain - k, w - k, g + k) >= save


@cache
def fold_overhead(nm):
    q = CHARTS[nm]
    bary = nm in ('bary_high', 'bary_mid')
    assert bary or nm.startswith('nested_') or nm.startswith('level_')
    w = Q(q['w'])
    K, U = fields(q, 'ymax ymax4' if bary else 'cap v4')
    h, S = (Q(), Q()) if bary else (Q(q['h']), Q(q['S']))
    nu = NU
    extra = Q('.006')
    H = 3 + J - nu
    assert Q('.314') <= w <= Q('.319') and 0 <= h <= Q('.021')
    assert 0 <= S <= Q('.176') and 0 < K < U <= (Q('.176') if nm == 'bary_mid' else Q('.118'))
    # Every setup term except H-w is majorized by a common list.
    # The unfolded numerical leg is charged up to one extra d.
    for row in q['second']:
        x, beta, m = [Q(row[z]) for z in ('x', 'beta', 'm')]
        vals = [2 + J + w, 2 + J + 2*K + w, 2 + J + 2*w, 2 + J + w + (1 - x)/4,
             2 + J + K + w, 2 + J + 2*K, 2 + 2*K + w, 3*K + x, 2 + J + 2*K + S]
        if bary:
            y, z, v, p, f, r0, r1 = [Q(row[t]) for t in ('y', 'z', 'v', 'p', 'f', 'rho', 'rho_w')]
            k = y + z; rho = max(r0, r1)
            vals.extend([3*y + z, 2 + J + k + y + w, x + 2*(m + f) + y, x + 1 - x - m + p + rho + v,
                         x + 1 - x - m + p + z, x + m + f, x + 2*y + 2*k, 2 + J - w + k + rho,
                         2 + J + k + w + v, 2 + J + 2*k + y + rho])
            guard('secondary.bary_atom', 2 + J - y - 2*w - 1 - extra)
        else:
            guard('secondary.slice', 1 - 2*w - m - extra)
        guard('secondary.setup', H - x/2 - beta - extra - max(vals))
    families = [(q, Q(), Q())] if bary else [(q['single'], Q(), Q())]
    if h:
        families.append((q['group'], h, S))
    for family, share, D in families:
        assert Q(family['loss4']) > Q('.0000001')
        for row in family['same']:
            x, g, k = [Q(row[z]) for z in ('x', 'g', 'k')]
            F = H - K + share
            T = 1 - x - g
            assert k + K < U
            vals = [2 + J + k, 2 + J + 2*k, 2 + J + w, 2 + J, 2 + J + w + k, 2 + J + w + T/4,
                     2 - nu - x + D + 2*w, x + D + g + 3*k, 2 + J + w + 2*k, 2 + J - K - k + 2*w,
                     2 - nu - x + D + w, 2 + J + w + (1 - x)/4, 2 - nu + share + D + w + 2*k,
                     2 + J + 2*w, 2 - nu + share + D + 2*k]
            guard('tertiary.setup', F - (w + x + share)/2 - extra - max(vals))
            guard('tertiary.band', 2 + J - K - k - 2*w + x + share - extra,
                  x + J - K - D, x - D)
    return h


@cache
def low_overhead():
    # Restore the numerical axis after both marker operations.
    q = CHARTS['low0']
    nu, w, D = NU, Q('.295'), Q('.006')
    H = 3 + J - nu
    assert Q(q['order']) == w and all(Q(v) >= Q(1, 2) for v in q['powers'])
    assert Q(q['alpha']) == 0 and Q(q['nu']) == nu
    assert [Q(z['tau']) for z in q['points'][1:]] == list(map(Q, ['.015', '.035', '.055', '.072']))
    for v in q['points'][1:]:
        xp, beta, k, y, t, z, rho, xf, vy, vt, b = [Q(v[j]) for j in
           ('tau', 'beta', 'k', 'y', 't', 'z', 'rho', 'xf', 'vy', 'vt', 'b')]
        f = k - y - t - z
        h = f + z
        (Mf, Pf), (Mo, Po) = [(sum((13 - int(a).bit_count())*Q(m) for a, m in v['quota'][s]),
                            sum(int(a).bit_count()*Q(m) for a, m in v['quota'][s])) for s in ('f', 'o')]
        T = 1 - xp - t
        vals = [2 + J + w + t, 2 + J + k + y + t, 2*y + h + 2*t, 2 + w + y + t, 3*y + h + 6*t,
              2 + J + 2*w + t, 2*(y + t) + k, 2 + k + w + t, 2 + J + k + w, 2 + J + k + y + t + w,
              2 + J + 2*k + y + t, 2 + J + w + (1 - xp)/4, xp + 2*(Mf + Pf) + y + f,
              xp + Mo + Po + rho + xf + vy + vt, xp + Mo + Po + z, xp + Mf + Pf + f, xp + 2*(y + t) + 2*k,
              2 + J - w + k + rho + vt, 2 + J + k + w + vy + vt, 2 + J + 2*k + y + t + rho, H - w]
        guard('low.secondary', H - xp/2 - beta - D - max(vals), w - k - xp/2 - beta,
                1 - t - 2*w - D, 1 + J - y - t - 2*w - D)
        for eta in [0, w]:
            a = 1 - eta/T
            B = a*(Mf - Po) + 1 + J - w + eta - h + z - y
            L = T - eta + a*(Po - Mf) - z
            W = w - eta + a*Po + f + y
            C = 1 - nu - xp
            assert xp + B + w + L + C == H - xp - k
            guard('low.secondary_scatter', L + w - W - D)
        F = H - y - t
        assert 0 < b < w/2
        for g, raw in zip([Q(), w], v['terminal']):
            K, m, o, p0 = map(Q, raw)
            T0 = T - g
            goal = b + g/2
            guard('low.read', w - K - goal)
            bills = [2 - nu - t + 2*K, 2 + J - y - t + 2*K, 2 + J + w + 2*K, 2 + 2*K, 3*K + xp + g,
                2 + J + w + K, 2 + J - y - t + w + 2*K, 2 + J - nu - y - t + w + 2*K,
                2 + J + 2*w, 2 + J + 2*K, 2 + J + w, 2 + J + 2*w - t]
            guard('low.terminal_setup', F - goal - D - max(bills), 1 - nu - K - 2*w + xp - D,
               T0 - w + xp - K - D)
            Cmin = 1 + J - y - g
            Lmax = T0 + p0 - m
            guard('low.transfer', Cmin - Lmax - D, Cmin - D - (w - xp + p0 + K))
            for lam0 in (0, w - xp):
                scale = 1 - lam0/T0
                L0 = T0 - lam0 + scale*(p0 - m)
                W0 = w - xp - lam0 + scale*p0 + K
                guard('low.original_guard', 1 - nu - w + lam0 - K - scale*(p0 + o), L0 - W0)
                for sigma in (0, g):
                    C0 = 1 + J - y - sigma
                    for d in (0, D):
                        x = xp - d
                        for extra in (0, d):
                            # For this affine identity also allow negative
                            # symbolic K-d. Physical tags use the split rule.
                            B = 1 - nu - w + lam0 + extra - K + d + scale*(m - p0)
                            L = L0 + d - extra
                            W = W0 - extra
                            C = C0 - d
                            assert x + sigma + B + w + L + C == F - g - K
                            assert W == w - x - lam0 - extra + scale*p0 + K - d
                            assert x + lam0 + extra - (K - d) >= xp + lam0 - K
                            assert C0*L0 <= (L0 + d)*(C0 - d)
                            if K > d:
                                guard('low.folded_right', L + w - W - d)
                                assert excess(L, W, C) <= excess(L0, W0, C0)

            # No labels in this branch. A singleton inner axis is
            # allowed at the upper degree endpoint.
            for x in (Q('.015'), Q('.072')):
                L = 1 - x - t - g
                W = w - x
                C = 1 + J - y - g - D
                guard('low.identity', L - W, C - W, L*C - W*(L + C), L + w - W - D)


def check_fold(nm, xp, beta, d, w):
    assert 0 < d < Q('.006')
    if nm == 'low0':
        assert Q('.015') <= xp - d < xp <= Q('.072')
        low_overhead()
        profile_counts['low_endpoints'] += 1
        return
    h = fold_overhead(nm)
    if nm == 'bary_mid':
        assert Q('.162') <= xp - d < xp <= Q('.190') and w == Q('.314') and not h
        profile_counts['mid_endpoints'] += 1
    else:
        assert Q('.177') <= xp - d < xp <= Q('.302') and Q('.317') <= w <= Q('.319')
    assert xp + h < w
    guard('secondary.read', w - xp/2 - beta - d)
    guard('tertiary.read', (w - xp - h)/2 - d)


def profile(name, data, offers):
    lo, hi, k, z, v, rho, phi, nu, y, *payload = map(Q, data['primary'].split())
    assert 0 < v - y < lo < hi <= e and 0 < z < k - v and 0 < k < Q('.176')
    assert 0 < nu < v and y >= 0
    h = k - v
    s = Q('.003095') if lo < Q('.0076') else Q()
    g = h - z - s
    fk = (8, 9, 10, 11)
    ok = (2, 3, 4)
    fixed = payload[:4]
    moved = payload[4:]
    assert len(moved) == len(ok) and min(payload) >= 0
    F = sum(fixed)
    M = sum(x*(13 - q)/q for x, q in zip(fixed, fk))
    O = sum(moved)
    T = sum(x*(13 - q)/q for x, q in zip(moved, ok))
    assert p + y + F + O < 1 and M + T + s < 1 and g > 0 and rho > z and 0 < phi and phi + nu < g + v
    free = nlog((1 + Q(12, 1<<12))/13)
    assert free*F/11 <= free*sum(x/q for x, q in zip(fixed, fk))
    assert free*sum(x/q for x, q in zip(fixed, fk)) > g
    assert free*sum(x/q for x, q in zip(moved, ok)) > rho
    B = M + z + 1 - p - O - k + s
    L = 1 - M + O - z - s
    W = p + O + k - z - s
    C = 1 - hi
    R0, M0, D0 = O + T - rho, O + phi + nu, O - rho - s
    assert B > 0 and B + L + p == 2 - k and W < min(L, C)
    assert R0 < L and M0 < W and 0 < D0 < min(R0, M0)
    price = L + C + k - Q('.145424')
    assert max(L + W - D0, W + C, L + C) < price
    params = (L/C, W/C, (R0 + M0 - D0)/(2*C), M0/(2*C), (R0 + D0)/(2*C), price/C)
    leaves, depth = certify(params, data['masses'])
    profile_counts['profile simplex leaves'] += sum(leaves)
    def tab(key, val):
        put(name + '.' + key, val)

    tab('primary_complete', hi + B + p + price)
    tab('positive', 3 + k - p)
    tab('raw_tail', 3 + k - p)
    tab('primary_reads', 3 - p + hi)
    tab('primary_right', hi + B + W + 1 + p)
    tab('frames', 5*h + 3*v + hi + 4*s)
    tab('fixed_cover', 2*(M + F) + g + hi)
    tab('transported_cover', 2*(T + O) + z + hi + s)
    tab('lookup', 2 + k + v + hi + s)
    tab('mixed', Q(9, 4) + p + 2*hi)
    tab('primary_phase', 2 + k + p + hi)
    tab('ordinary_rotation', 2 + k + hi + p + s)
    tab('ordinary_chunks', 2 + k + hi + s)
    # Fixed donor tags and cuts partition the actual occurrence list.
    # The following setup bounds also include every chart and direction.
    y0 = max(y, Q('.0032'))
    assert y0 <= Q('.00955')
    assert 0 < (y0 - CUT)/SCALE < NU
    assert SCALE*Q('.319') < p < SCALE*Q('.34')
    assert 1 - 2*p - y0 > 0 and 1 - p - y0 - SCALE*Q('.319') > 0
    tab('I.rotation', 2 + k + hi + p)
    tab('I.cut_headers', k + hi + y0 + CUT + p)
    tab('I.cut_points', 2 + hi + k)
    tab('I.degree', Q(9, 4) + p + 2*hi)
    tab('I.phase', 2 + k + hi + p)
    tab('P.piece_degree', Q(9, 4) + p + 2*hi)
    tab('P.piece_phase', 2 + k + hi + p + s)
    assert 0 <= s < CUT and 2 - 3*p - hi - y - s > 0

    @cache
    def chi(b):
        if not b:
            return Q(), Q(), Q()
        sf, df = measures(fixed, fk, b)
        om, od = measures(moved, ok, b)
        gap = Q('.000003')
        moved_self = min(om, phi + rho)
        scores = (v + sf + min(s + moved_self, od) - gap,
                df + min(nu + s + moved_self, od) - gap,
                min(s + min(om, rho), od) - gap)

        return scores

    for family, field in enumerate(('self', 'cross', 'pure')):
        pure = family == 2
        K = z + s if pure else k
        d = data[field]
        left = Q(d['min'])
        power = Q(d['power'])
        assert 0 < power <= 2
        assert left > 0 and chi(power)[family] > K + power*left
        for j, line in enumerate(d['strips']):
            typ, aa, bb, pp, *vertices = line
            ta, tb, b = map(Q, (aa, bb, pp))
            assert ta == left and ta < tb <= p
            left = tb
            assert typ in ('I', 'B', 'P', 'T')
            # A type I segment must stay inside a single verified chord.
            if typ == 'I':
                assert len(vertices) == 1 and b == 0 and ta >= 0 and tb <= p
                lt = ta
                for ii, (ru, curve, index, b0, dig) in enumerate(vertices[0]):
                    rt, b0, dig = map(Q, (ru, b0, dig))
                    assert 0 <= dig <= lo
                    assert lt < rt <= tb and 0 <= b0 <= 2
                    order, knots = offers[curve]
                    assert SCALE*order < p
                    assert type(index) is int and 0 <= index < len(knots) - 1
                    (x0, v0), (x1, v1) = knots[index:index + 2]
                    for edge, t0 in enumerate([lt, rt]):
                        x = (t0 + dig)/SCALE
                        assert x0 <= x <= x1 and 1 - p - y0 - t0 > 0 and 1 - t0 - CUT > 0
                        beta = v0 + (x - x0)*(v1 - v0)/(x1 - x0)
                        nu0 = (y0 - CUT)/SCALE
                        prior = hi + y0 + CUT + SCALE*(3 + CUT/SCALE - nu0 - x/2 - beta)
                        assert prior == 3 + hi - (t0 + dig)/2 - SCALE*beta
                        if dig:
                            check_fold(curve, x, beta, dig/SCALE, order)
                            profile_counts['fold_endpoint'] += 1
                        full = prior + K - chi(b0)[family] + t0*b0
                        assert full <= 3 - delta, (name, field, j, ii, t0, b0, float(full))
                        tab('%s.%02d.I.%02d.%s.%d'%(field, j, ii, curve, edge), full)
                    profile_counts['I_segment'] += 1
                    lt = rt
                assert lt == tb
                profile_counts['I'] += 1
                continue
            # For B, T and P use both chart-count endpoints and both exchanges.
            assert len(vertices) == 4
            assert 0 <= b <= 2
            x = chi(b)[family]
            label = field + '.%02d.'%j + typ + '.'
            profile_counts[typ] += 1
            for pos, ((t, a), raw) in enumerate(zip(((ta, lo), (ta, hi), (tb, lo), (tb, hi)), vertices)):
                key = label + str(pos) + '.'
                def add(tag, u):
                    tab(key + tag, u)

                # Actual count at this exchange is <= n^pop.
                pop = K - x + b*t
                base = delta + pop
                card = list(map(Q, raw.split()))
                def check(tag, cost):
                    assert cost + pop <= 3 - delta, (name, key, tag, float(cost + pop), float(base))
                    add(tag, cost + pop)

                if typ == 'B':
                    w,  = card
                    assert 0 < w <= p and w + 2*a < 1 - t - y
                    assert 1 - t - a - s + 1 - p - w - y > 0 and 1 - t - a - s > w
                    q = 1 - a - w
                    B2 = q - a
                    L2 = 1 - t - s
                    W2 = w + 2*a
                    C2 = 1 - t - y
                    price2 = a + t + y + s + B2 + w + mm(L2, W2, C2)
                    assert price2 == 3 - t - a + excess(L2, W2, C2)
                    check('full', price2)
                    check('read', 3 - w)
                    add('right', K + a + t + s + B2 + W2 + 1 - t)

                elif typ == 'T':
                    l1, l2, a2, a3, m, f, Z, m3, f3, Z3, w, zp = card
                    assert 0 < w <= p and 0 < zp < min(m, w) and zp < first_beta(m, f)
                    assert min(l1, l2, m, m3, Z, Z3) > 0 and 0 <= a2 <= a and 0 <= a3 <= a
                    assert 0 < Z < m and Z < w and Z < cross(m, f)
                    assert Z3 < cross(m3, f3)
                    assert m < 1 - t - a - s - w - a2 - l1 and m3 < 1 - t - a - s - w - a3 - l2
                    assert 1 - w - a - a2 - l1 > f and 1 - w - a - a3 - l1 - l2 > f3
                    assert 1 - 2*a - w - l1 - m - s > 0
                    assert 1 - t - s - a + 1 - 2*w - y > 0
                    assert 1 - t - s - a - m + 1 - 3*a - l1 - 2*w - y > 0
                    assert w + a + a3 + l2 - zp > 0
                    q2 = 1 - a - w
                    q3 = 1 - a - w - l1
                    U = 1 - t - s
                    B2 = q2 - a2 - l1 + m
                    L2 = U - m
                    W2 = w + a + a2 + l1
                    C2 = 1 - t - a - y + a2
                    B3 = q3 - a3 - l2 + m3
                    L3 = U - zp - m3
                    W3 = w + a - zp + a3 + l2
                    C3 = 1 - t - a - y + a3
                    assert W2 <= min(L2, C2) and W3 <= min(L3, C3)
                    assert W2 + a - a2 <= L2 + w and W3 + a - a3 <= L3 + w
                    assert w + a + a3 + l2 < 1 - t - a - y + a3
                    secondary = a + t + y + s + B2 + w + mm(L2, W2, C2)
                    tertiary = a + t + y + s + 2*l1 + zp + B3 + w + mm(L3, W3, C3)
                    reads2 = a + t + y + s + (U + 1 - y) + q2 + (a - a2)
                    reads3 = a + t + y + s + 2*l1 + Z + (U - Z + 1 - y) + q3 + (a - a3)
                    positive2 = a + t + y + s + 2*l1 + Z + U - Z + 2 - a - y - l1 - w
                    positive3 = 2 + y + l1 + l2 + 1 - y - w
                    raw = a + t + y + s + 2*l1 + Z + (U - Z + 1 - y) + (1 - l1 - Z + l2 - Z3)
                    assert secondary == 3 - t - a - l1 + excess(L2, W2, C2)
                    assert tertiary == 3 - t - a + l1 - l2 + excess(L3, W3, C3)
                    assert reads2 == 3 - w + a - a2 and reads3 == 3 - w + l1 + a - a3
                    assert positive2 == 3 - w + l1 and positive3 == 3 - w + l1 + l2
                    assert raw == 3 + a + l1 + l2 - Z - Z3
                    for tag, u in (
                      ('secondary_full', secondary), ('tertiary_full', tertiary),
                      ('secondary_read', reads2), ('tertiary_read', reads3),
                      ('secondary_positive', positive2), ('tertiary_positive', positive3),
                      ('secondary_direct', 3 - w + l1), ('tertiary_raw', raw)):
                        check(tag, u)
                    assert t > l1
                    add('D30', Q(9, 4) + s + a + y + k + w - t/4)
                    for table in ('D40', 'D50'):
                        add(table, Q(9, 4) + s + a + y + k + w + l1 - t/4)
                    add('prefix', s + 2 + y + k - w + f + 3*l1)
                    add('phase2', s + 2 + y + k + w + l1)
                    add('phase3', s + 2 + y + k + w + l1 + l2)
                    add('rotation2', s + 2 + k + a - t + w)
                    add('rotation3', s + 2 + k + a - t + w + 2*l1)
                    add('frames2', 6*l1)
                    add('frames3', s + a + t + y + k + 2*l1 + m + 4*l2)
                    add('lists', s + 2 + y + k + 2*l1 + l2)

                elif typ == 'P':
                    w, h0, m, o, f, gam, tag, *site = card
                    l = h0 - a
                    assert 0 <= l and 0 < w <= p and 0 <= gam <= a and tag >= 0
                    assert 1 - a - w - f - o - gam - tag > 0 and t + a + y + tag >= l
                    omit = 1 - t - s - m
                    assert omit > w and m > 0 and f > 0 and o > 0
                    assert 1 - t - s + 1 - p - w - y - a > 0
                    # Two independent exchange sections at degree zero.
                    Y = cross(m, f) + cross(omit, o)
                    # Use the row pieces at incidence rate 1-a. The marked
                    # numerical digit uses a-gam positions on the right.
                    q = 1 - a - w
                    B2 = q - gam - tag + m - o
                    L2 = 1 - t - s - m + o
                    W2 = w + a + l + gam + o
                    C2 = 1 - t - a - y + gam
                    assert W2 <= min(L2, C2)
                    if site:
                        alpha, c, H = site
                        assert 0 < alpha < 1 and 0 < c < l and H > 0
                        Y = (cross(m, f) + (1 - alpha)*cross(omit, o) + min(c, alpha*cross(omit, o)) - Q('.000002'))
                        R2 = alpha*L2
                        M2 = alpha*o + c
                        D2 = alpha*o
                        assert D2 < min(R2, M2) and R2 < L2 and M2 < W2
                        price2 = L2 + C2 + H
                        assert max(L2 + W2 - D2, W2 + C2, L2 + C2) < price2
                        params = (L2/C2, W2/C2, (R2 + M2 - D2)/(2*C2), M2/(2*C2), (R2 + D2)/(2*C2), price2/C2)
                        leaves, depth = certify(params, data['sites'][field + str(j) + '.' + str(pos)])
                        profile_counts['site simplex leaves'] += sum(leaves)
                    else:
                        H = excess(L2, W2, C2)
                        price2 = L2 + C2 + H
                    o1 = o*(1 - w/omit)
                    L1 = omit - w + o1
                    W1 = a + l + gam + o1
                    assert excess(L1, W1, C2) <= H
                    product = a + t + s + y + tag - l + B2 + w + price2
                    assert product == 3 - t - h0 + H
                    # All pieces use the same order w and port rate w+a at eta=0.
                    read = 2 + a + q + a - gam
                    raw = 2 + a + tag + 1 - tag + l - Y
                    pos3 = 2 + y + l + 1 - y - w
                    assert read == 3 - w + a - gam and raw == 3 + h0 - Y and pos3 == 3 - w + l
                    check('full', product)
                    check('read', read)
                    check('raw', raw)
                    check('positive', pos3)
                    add('D30', Q(9, 4) + s + pop + a + y + tag + l + w - t/4)
                    add('phase', s + 2 + y + K + l + w)
                    add('empty', s + 2 + y + K + a + tag + l)
                    add('frames', s + K + t + a + y + tag + 4*l)
                    add('right', s + 2 + K + a + m)
                    add('rotation', s + 2 + K + a + w)
        assert left == p
    return lo, hi


def verify_measured(offers):
    terminal()
    terminal(True)
    left = Q(".00045")
    for name, data in PROFILES.items():
        lo, hi = profile(name, data, offers)
        assert left == lo
        left = hi
    assert left == e
    key = max(rates, key = rates.get)
    print("Measured profiles", len(PROFILES), "range", float(Q(".00045")), "to", float(left))
    print(dict(profile_counts))
    print("Measured charges", len(rates), "maximum", rates[key], float(rates[key]), "at", key)
    assert len(PROFILES) == 42 and len(rates) == 17916
    assert rates[key] < Q("2.854827") < MEASURED
    return rates[key]


# 6. Cost of the reductions (Sections 4 to 10 and Appendices C and E)

def fit(x):
    r, q, width = Q(".15"), 2 + P + x, 1 + P
    outer, equations = 1 + r, q
    assert x <= Q(".100") and r < P
    short = []
    for cut in map(Q, (".16", ".24", ".36", ".54", ".64")):
        short.append(q + 2*cut + x)
        q = max(Q(2), q) - cut
    assert q == Q("1.36")
    return [2 + P + x, 2 + 2*P - r, 3 - r, *short, mm(outer, q, outer) + x,
            max(3 - cut, width + q) + x, 2*width + x, equations + 3*x,
            equations + 4*x, Q(9, 4)*outer + 2*x, 2*outer + 3*x]


def counts(x):
    gamma = Q(".570")
    assert gamma + x + mm(1, 1, 1 - x) == gamma + 2 + 1/(4*(1 - x))
    rates = [2 + P + gamma/2 + 2*x, 2 + gamma/2 + 4*x, 2 + P + 2*x, 3 + P + x - gamma,
             x + gamma + mm(1, 1, 1 - x), 2 + gamma + x, 2 + 2*x]
    assert max(rates) < Q("2.850")
    return rates


def filter_cost(x, t):
    cap, trial = stages(t)
    return max(Q(9, 4) + cap + 3*x, 2 + trial + 4*x)


def exact_gain(r, gain, half):
    """Clear the binomial denominator. For odd j round 1/sqrt(2) upward."""
    root = isqrt(1 << 79) + 1
    assert 2 * root**2 > 1 << 80
    m = 12000 - r
    assert r >= m > 0 and gain > 0
    total, ways = 0, 1
    for j in range(m + 1):
        if half:
            total += ways * (root if j % 2 else 1 << 40) << (m//2 - j//2)
        else:
            total += ways << (m - j)
        if j < m:
            ways, rem = divmod(ways*(r - j)*(m - j), (j + 1)**2)
            assert rem == 0
    assert (total << gain) < comb(12000, r) << (m//2 + 40 if half else m)
    return Q(gain, m)


def ordered(ee, end, ss, bb, ll, gg, r1, h1, r2, h2, saving):
    e, s, B, ell, g, u = map(Q, (ee, ss, bb, ll, gg, saving))
    x, pilot = Q(".201" if u else ".203"), Q(".85453")
    y = 3*x
    if u:
        hi = Q(end)
        beta = pilot - 2*P - 2*hi - Q(".0007")
        assert e < hi <= Q(".095") and beta > 2*u
        assert max(3 + u - x - beta, 3 + hi - pilot/2 - beta/2, 3 - beta - x) < 3 - x - u
        prep = [2 + pilot]
    else:
        prep = [1 + x + mm(1, y, y - e), 2 + x + y, 1 + x + 2*y, 2 + y]
    a = exact_gain(r1, h1, True)
    b = ell * exact_gain(r2, h2, False)
    q1, q2 = (1 + x - B)*r1/(12000 - r1), ell*r2/(12000 - r2)
    lam = (x - g)/2
    assert 0 < s < x - u and 0 < g < e < x < B <= 1 and 1 + x - B + s < Q(".46")
    assert a < Q(1, 2) and b > x and min(q1, q2) > 0 and max(q1, q2) < 1 - 2*x - e
    assert 2*x + s + e < B and 2*x + e + lam < min(1 + g - ell, 1 - x + g)
    assert max(phi(1 + g - ell, 2*x + e, 1 - x + g), phi(1, 2*x + e, 1 - x)) < e - g
    product = mm(1 + x, 1, 1)
    return prep + [
        # Hash, full primary, aligned and separate subpools, memberships, phases.
        x + product, 2 + 2*x, 3 - x, 3 - s - e - u + phi(1, 2*x + e, 1),
        3 - s - e - u + phi(B, 2*x + s + e, 1), x + s + product, 3 - B + 2*x,
        2 + x + s + q1, 2 + 2*x + s, 2 + 3*x + s, x + 4*s,
        # Common bound for raw/positive visits, marker replay and terminal reads.
        3 - x + s - u, 3 - x/2 + s - (1 + x - B)*a - g/2 - u, 3 - x - g,
        2 + x + s + lam, 2 + x + s + q2 - b + lam, 2*x + s - g/2 + product - x/2,
        2*lam + product, 2 + 3*x + s + lam, 2*x + s + 4*lam,
    ]


def verify_reductions(single_peak, measured_peak):
    small, main, random = map(Q, (".00050", ".095", ".100"))
    assert Q(".00045") < small < main
    integer = max(filter_cost(Q(), 2), Q(9, 4) + P, 3 - P)
    assert integer == 3 - P < SINGLE and single_peak < SINGLE
    full100 = ordered(".100", ".100", ".055", "1", ".406", ".064", 8501, 1193, 6581, 2716, 0)
    full095 = ordered(".095", ".095", ".057", ".993", ".403", ".0605", 8440, 1200, 6636, 2710, 0)
    exceptions = [
        ordered(".036", ".060", ".072", ".96", ".39", ".016", 8235, 1241, 6897, 2683, ".048"),
        ordered(".060", ".080", ".068", ".96", ".39", ".038", 8235, 1241, 6897, 2683, ".028"),
        ordered(".080", ".095", ".065", ".974", ".394", ".05", 8297, 1231, 6788, 2696, ".0138"),
    ]
    assert max(full100) < Q("2.853000")
    randomized = max(fit(random) + counts(random) + full100 +
                     [2 + P, Q(9, 4) + P, 2 + 2*random, 3 - P, 3 - 30])
    assert randomized == Q(155209, 54400)
    assert randomized < Q("2.853107") < SINGLE < Q("2.8543")
    pilot = Q(".85453")
    first_scan = 3 + 2*P + 2*small - Q(".85")
    second_scan = 3 + 2*P + 2*Q(".036") - pilot
    assert first_scan < Q("2.788") and second_scan < Q("2.854")
    filters = max(filter_cost(small, 2), filter_cost(main, 8))
    assert filters < Q("2.854259")
    first = max(fit(small) + counts(small) + [Q("2.85"), first_scan, 3 - P + small, SINGLE + small])
    second = max(fit(main) + counts(main) + full095 +
                 [2 + pilot, second_scan, 3 - P, measured_peak, *map(max, exceptions)])
    assert first == SINGLE + small == Q("2.85479")
    assert max(first, second, filters) < MEASURED < Q("2.8549")
    print("Integer reduction outside listing", float(integer))
    print("Las Vegas outside listing", randomized, float(randomized))
    print("Full ordered reporting .100, .095", float(max(full100)), float(max(full095)))
    print("Exception intervals", *(float(max(v)) for v in exceptions))
    print("Deterministic first, second and filtering", *(float(x) for x in (first, second, filters)))


# 7. Finite identity tests

def check_packing():
    # The four-term test has an additional offset.
    for orders, offsets in (((2, 4, 2), (-1, 0)), ((4, 8), (-1, 0, 1))):
        q = prod(2 * g for g in orders)
        assert q & (q - 1) == 0
        digits = list(product(*(range(g) for g in orders)))

        def pack(vector):
            value = 0
            for d, g in zip(vector, orders):
                value = value * (2 * g) + d
            return value

        for z in digits:
            choices = [[(a + b) % g + lift * g for b in offsets for lift in (0, 1)]
                       for a, g in zip(z, orders)]
            targets = Counter(pack(t) for t in product(*choices))
            assert max(targets) < q and max(targets.values()) == 1
            for x, y in product(digits, repeat=2):
                total = pack(x) + pack(y)
                passed = all((a + b - c) % g in {d % g for d in offsets}
                             for a, b, c, g in zip(x, y, z, orders))
                assert total < q and targets[total % q] == int(passed)

    for g, r in ((4, 11), (8, 17)):
        h = [g * a // r for a in range(r)]
        for a, b, c in product(range(r), repeat=3):
            assert (h[a] + h[b] - h[(a + b) % r]) % g in (0, g - 1)
            d = (a + b - c) % r
            assert (h[a] + h[b] - h[c] - h[d]) % g in (0, 1, g - 1)


def violations(x, y, z, width):
    carry = x ^ y ^ z
    if carry & 1:
        yield -1
    for i in range(width):
        left = sum((t >> i) & 1 for t in (x, y, carry))
        if left != ((z >> i) & 1) + 2 * ((carry >> (i + 1)) & 1):
            yield i


def check_prefixes():
    for width in range(1, 6):
        for x, y, z in product(range(1 << width), repeat=3):
            assert bool(list(violations(x, y, z, width))) == (x + y != z)

    def passes(x, y, z):
        for g, r, b in ((4, 29, 13), (2, 17, 9)):
            u, v, w = (g * (b * t % r) // r for t in (x, y, z))
            if (u + v - w) % g not in (0, g - 1):
                return False
        return True

    new_tie = repeated_error = False
    # A row and a column determine one output. The shifts include the index tag.
    for n, bound in ((2, 3), (3, 1)):
        vectors = list(product(range(-bound, bound + 1), repeat=n))
        for row, col in product(vectors, repeat=2):
            a = [n * v + k for k, v in enumerate(row)]
            b = [n * v for v in col]
            shift = min(a) + min(b)
            data = [(v - min(a), w - min(b)) for v, w in zip(a, b)]
            width = max(max(pair) for pair in data).bit_length() + 1
            z = 0
            for s in reversed(range(width)):
                counts, exact, errors = Counter(), Counter(), set()
                for k, (v, w) in enumerate(data):
                    x, y = v >> (s + 1), w >> (s + 1)
                    bits = (v >> s & 1, w >> s & 1)
                    if x + y == z:
                        exact[bits] += 1
                    if passes(x, y, z):
                        counts[bits] += 1
                        for _ in violations(x, y, z, width):
                            repeated_error |= (k, bits) in errors
                            errors.add((k, bits))
                for _, bits in errors:
                    counts[bits] -= 1
                assert min(counts.values()) >= 0 and +counts == exact
                old = z
                z = 2 * old + min(sum(bits) for bits in +counts)
                assert z == min((v >> s) + (w >> s) for v, w in data)
                new_tie |= any((v >> s) + (w >> s) == z and
                               (v >> (s + 1)) + (w >> (s + 1)) > old for v, w in data)
            assert divmod(z + shift, n) == min((row[k] + col[k], k) for k in range(n))
    assert new_tie and repeated_error


def add_marks(bucket, k, weight):
    for j in range(3):
        bucket[j] += weight * (k + 1) ** j


def check_peeling():
    # Each partition pairs a name with its neighbour in one bit.
    addresses = [[(bit, k & ~bit) for bit in (1, 2, 4)] for k in range(8)]
    for weights in product((0, 1, 3), repeat=8):
        if sum(w > 0 for w in weights) > 4:
            continue
        buckets = defaultdict(lambda: [0, 0, 0])
        for k, w in enumerate(weights):
            for slot in addresses[k]:
                add_marks(buckets[slot], k, w)
        queue = deque(buckets)
        recovered = [0] * 8
        while queue:
            c, u, v = buckets[queue.popleft()]
            assert c >= 0 and (c > 0) == (u > 0) == (v > 0)
            if c == 0 or c * v != u * u:
                continue
            k = u // c - 1
            assert u % c == 0 and 0 <= k < 8 and recovered[k] == 0
            recovered[k] = c
            for slot in addresses[k]:
                add_marks(buckets[slot], k, -c)
                queue.append(slot)
        assert tuple(recovered) == weights and not any(map(any, buckets.values()))


def check_shared_row():
    # Only row zero requests outputs. None masks a term or skips a request.
    q = 8
    rows = [[(0, 7), (0, 7), (1, 2), (2, None)], [(2, 0), (2, 0)], [(3, 4), (4, 7)]]
    columns = [(1, 6, 0, None, 1), (1, 6, 0, None, 1), (None, None, 0, 4, 0), (1,) * 5]
    targets = (0, 0, 0, None)
    inverse = defaultdict(list)
    for j, (col, z) in enumerate(zip(columns, targets)):
        for k, y in enumerate(col):
            if y is not None and z is not None:
                inverse[k, (y - z) % q].append(j)
    for phase in product(range(q), repeat=len(rows)):
        coefficients = defaultdict(lambda: [0, 0, 0])
        for i, row in enumerate(rows):
            for k, x in row:
                for j, col in enumerate(columns):
                    if x is not None and col[k] is not None:
                        add_marks(coefficients[j, (x + phase[i] + col[k]) % q], k, 1)
        read = [coefficients[j, (z + phase[0]) % q] for j, z in enumerate(targets)
                if z is not None]
        if phase == (0, 0, 0):
            assert read[0][0] == 6 and read[2][0] == 3
        for i, row in enumerate(rows[1:], 1):
            for k, x in row:
                for j in inverse[k, (-x + phase[0] - phase[i]) % q]:
                    add_marks(read[j], k, -1)
        assert read == [[3, 4, 6], [3, 4, 6], [0, 0, 0]]


def check_rotations():
    for q in (2, 4, 8, 16, 32):
        for x, y in product(range(q), repeat=2):
            # Opposite directed edges use opposite phase differences.
            assert ((x - y) % q + (y - x) % q) % q == 0
            for b in range(q.bit_length()):
                mask = (1 << b) - 1
                for sign in (-1, 1):
                    z = (x + sign * y) % q
                    assert (z & mask) == (((x & mask) + sign * (y & mask)) & mask)
                    if 1 << b < q:
                        other = z ^ (1 << b)
                        assert (other & mask) == (z & mask) and (x + sign * y - other) % q

    # Reversing the current arrays gives both correlations at positive shift s.
    degree, demand = [2, 0, 3, 1, 0, 0, 8, 0], [1, 0, 0, 0, 2, 0, 0, 1]
    fixed_degree, fixed_demand = [0, 3, 0, 7, 0, 1, 0, 2], [1, 0, 0, 0, 0, 1, 0, 3]
    q = len(degree)
    for current, fixed in ((degree, fixed_demand), (demand, fixed_degree)):
        convolution = [0] * q
        for i, j in product(range(q), repeat=2):
            convolution[(i + j) % q] += current[-i] * fixed[j]
        for s in range(q):
            shifted = current[-s:] + current[:-s]
            assert convolution[s] == sum(x * y for x, y in zip(shifted, fixed))
        assert convolution[1:] != convolution[:0:-1]


def run_checks():
    check_packing()
    check_prefixes()
    check_peeling()
    check_shared_row()
    check_rotations()
    print("Checked packing, prefixes, buckets, shared rows and rotations.")


def main():
    run_checks()
    offers = verify_charts()
    costs = verify_single(offers)
    peak = verify_measured(offers)
    verify_reductions(max(costs.values()), peak)
    print("Integer 2.8543, Las Vegas real 2.8543, deterministic real 2.8549.")
    print("PASS")


if __name__ == "__main__":
    main()
