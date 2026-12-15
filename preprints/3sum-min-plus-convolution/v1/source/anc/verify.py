"""Deterministic Algorithms for 3SUM and Min-Plus Convolution over the Reals

Run python3 anc/verify.py on Linux with Python 3.11+ and g++ (C++17).
--rates omits the six subdivisions. PARALLEL sets the number of processes.
The final section contains the four plain-text C++ sources for outward
interval arithmetic. They are compiled in a temporary directory.
"""
from types import SimpleNamespace

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

def verify_subtree(task):
    return g07_verify_tools.worker(task)


def standalone_spectral_section():
    from fractions import Fraction as Q
    from functools import cache
    from itertools import combinations
    from math import comb, isqrt, lcm, prod

    @cache
    def log_lower(x):
        """Lower bound on log_2(x) by dyadic truncation and an atanh series."""
        x = Q(x)
        assert x > 0
        s = x.numerator.bit_length() - x.denominator.bit_length()
        x = x / Q(2) ** s
        if x < 1:
            s -= 1
            x *= 2
        assert 1 <= x < 2
        den = 1 << 48
        y = Q(x * den // 1, den)
        t = (y - 1) / (y + 1)
        assert 0 <= t <= Q(1, 3)
        series = lambda r: sum((r ** j / j for j in range(1, 38, 2)))
        w = Q(1, 3)
        upper = series(w) + w ** 39 / (39 * (1 - w * w))
        return s + Q(den * series(t) / upper // 1, den)

    def pack(values):
        values = tuple(map(Q, values))
        den = lcm(*(v.denominator for v in values))
        return tuple((int(v * den) for v in values))
    CYC = ((0, 1, 2), (1, 2, 0), (2, 0, 1))
    ORIGIN = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    PAIRS = tuple(combinations(range(3), 2))

    @cache
    def exponents(d):
        return tuple(((i, j, d - i - j) for i in range(d + 1) for j in range(d + 1 - i)))

    class Form(dict):
        """Sparse homogeneous polynomials over integers in z0,z1,z2."""

        def __add__(self, other):
            if other == 0:
                return self
            result = Form(self)
            for exp, b in other.items():
                result[exp] = result.get(exp, 0) + b
            return result
        __radd__ = __add__

        def __sub__(self, other):
            return self + -1 * other

        def __mul__(self, other):
            if type(other) == int:
                return Form(((e, a * other) for e, a in self.items()))
            output = Form()
            for (i, j, k), a in self.items():
                for (x, y, z), b in other.items():
                    e = (i + x, j + y, k + z)
                    output[e] = output.get(e, 0) + a * b
            return output
        __rmul__ = __mul__

        def vector(self, d):
            assert all((sum(e) == d for e, v in self.items() if v))
            return tuple((self.get(e, 0) for e in exponents(d)))

    @cache
    def substitution(d, a, b):
        """Map vertex b to (vertex a + vertex b)/2, clearing 2^d."""
        assert a != b
        lookup = {e: i for i, e in enumerate(exponents(d))}
        rows = [[] for _ in lookup]
        for exp, index in lookup.items():
            for r in range(exp[a] + 1):
                new = list(exp)
                new[a] -= r
                new[b] += r
                scale = comb(exp[a], r) << d - exp[b] - r
                rows[lookup[tuple(new)]].append((index, scale))
        return rows
    return SimpleNamespace(**locals())

standalone_spectral_tools = standalone_spectral_section()

def adaptive_spectrum_section():
    Form = standalone_spectral_tools.Form
    ORIGIN = standalone_spectral_tools.ORIGIN
    PAIRS = standalone_spectral_tools.PAIRS
    CYC = standalone_spectral_tools.CYC
    pack = standalone_spectral_tools.pack
    substitution = standalone_spectral_tools.substitution
    return SimpleNamespace(**locals())

adaptive_spectrum_tools = adaptive_spectrum_section()

def verify_star_section():
    log_lower = standalone_spectral_tools.log_lower
    return SimpleNamespace(**locals())

verify_star_tools = verify_star_section()

def verify_marker_section():
    from math import prod
    Form = adaptive_spectrum_tools.Form
    ORIGIN = adaptive_spectrum_tools.ORIGIN
    PAIRS = adaptive_spectrum_tools.PAIRS
    CYC = adaptive_spectrum_tools.CYC
    pack = adaptive_spectrum_tools.pack
    substitution = adaptive_spectrum_tools.substitution

    def poly(pair, w, tilt, excess):
        p0, p1, p2, excess, *ww = pack((*pair, excess, *w))
        gamma = ww[1] + excess
        tau = pack(tilt)
        assert min(*pair, excess) >= 0 and min(ww) > 0 and (min(tau) > 0)
        z = [Form({e: 1}) for e in ORIGIN]
        total = sum(z)
        delta = prod((total - v for v in z))
        S = [total * v * (total - v) for v in z]
        E = 2 * prod(z)
        T = [2 * v - E for v in S]
        R = [(total - z[i]) * total - z[j] * z[k] for i, j, k in CYC]
        for i in range(3):
            assert not any((T[i] - 2 * z[i] * R[i]).values())
        rad = prod(R)
        D = sum((t * v for t, v in zip(tau, T)))
        J = gamma * delta - p0 * S[0] - p1 * S[1] - p2 * S[2]
        assert min(J.vector(3)) >= 0
        wt = sum((ww[i] ** 2 * tau[j] * tau[k] * T[j] * T[k] for i, j, k in CYC))
        SQ = rad * sum((tau[j] * tau[k] * T[i] + tau[i] ** 2 * E for i, j, k in CYC))
        SQ = SQ + sum((2 * tau[j] * tau[k] * z[i] * z[j] * z[j] * z[k] * z[k] * R[j] * R[k] for i, j, k in CYC))
        P = 4 * prod(tau) * rad * D * J * J - wt * SQ
        return P.vector(15)

    def verify(pair, w, tau, excess, depth=24, pr=False):
        coeffs = poly(pair, w, tau, excess)
        todo = [(ORIGIN, coeffs, 0)]
        maxdepth = 0
        count = 0
        while todo:
            tri, v, d = todo.pop()
            maxdepth = max(maxdepth, d)
            if min(v) >= 0:
                count += 1
                continue
            if d >= depth:
                if pr:
                    print('failed', tri, flush=True)
                return None
            sq = lambda pair: sum(((x - y) ** 2 for x, y in zip(tri[pair[0]], tri[pair[1]])))
            i, j = max(PAIRS, key=sq)
            for a, b in ((i, j), (j, i)):
                child = tuple((tuple((x + y for x, y in zip(row, tri[a]))) if k == b else tuple((2 * x for x in row)) for k, row in enumerate(tri)))
                v2 = tuple((sum((v[k] * weight for k, weight in row)) for row in substitution(15, a, b)))
                todo.append((child, v2, d + 1))
        return (count, maxdepth)
    return SimpleNamespace(**locals())

verify_marker_tools = verify_marker_section()

def verify_hybrid8_section():
    from fractions import Fraction as Q
    log_lower = verify_star_tools.log_lower
    verify = verify_marker_tools.verify
    return SimpleNamespace(**locals())

verify_hybrid8_tools = verify_hybrid8_section()

def four_site_rate_section():
    from math import comb
    from itertools import combinations
    Q = verify_hybrid8_tools.Q
    log_lower = verify_hybrid8_tools.log_lower
    verify = verify_hybrid8_tools.verify
    S = range(1, 4)

    def moments():
        sites = {i: [set(t) for t in combinations(range(4), i)] for i in S}
        T = {}
        for i in S:
            for A in sites[i]:
                cy = [{x ^ g for x in A} for g in range(4)]
                assert sum((Q(2) ** (-len(B - A)) for B in cy)) / 4 == Q(5, 8)
                assert sum((Q(2) ** len(B - A) for B in cy)) / 4 <= Q(5, 2)
                for j in S:
                    low = sum((Q(2) ** (-len(B - A)) for B in sites[j])) / comb(4, j)
                    high = sum((Q(2) ** len(B - A) for B in sites[j])) / comb(4, j)
                    assert low == sum((comb(i, k) * comb(4 - i, j - k) * Q(2) ** (k - j) for k in range(min(i, j) + 1))) / comb(4, j)
                    assert high ** 2 * Q(2) ** (i - j) <= Q(5, 2) ** 2
                    assert T.setdefault((i, j), low) == low
        print('Cross negative matrix', [[str(T[i, j]) for j in S] for i in S])
        return T

    def check():
        p, k, L, ms, d, s, lam, phi = map(Q, ('.337313', '.1728005', '.17280076', '.0717187', '.28607896', '.06142361', '.379052', '.0082895'))
        Y = dict(zip(S, map(Q, ('1', '1.496325', '2.243713'))))
        W = 1 - p
        f = W - L
        V = 2 * f + d - s
        mf = p - ms - s
        Uf = V - mf
        B = L - k
        q = mf + s
        G = Uf + B + q
        assert min(B, k - s, d - s, p - d, W - p, ms, mf, Uf - f - d, f - lam) > 0
        N = V / 4
        n = {2: Q('.01452')}
        n[3] = (f - N - n[2]) / 2
        n[1] = N - n[2] - n[3]
        assert min(n.values()) > 0
        assert sum(n.values()) == N and sum((i * n[i] for i in S)) == f
        print('N_i', *(str(n[i]) for i in S), 'N', N)
        T = moments()
        psi = N * log_lower(Q(8, 5))
        chi = sum((n[i] * log_lower(Y[i] * N / sum((T[i, j] * Y[j] * n[j] for j in S))) for i in S))

        def ent(i):
            return sum((Q(comb(i, k), 2 ** i) * log_lower(Q(2 ** i, comb(i, k))) for k in range(i + 1)))
        Hs = sum((n[i] * ent(i) for i in S))
        Hr = sum((n[i] * ent(4 - i) for i in S))
        margin = (L * log_lower(Q(4, 3)) - ms, psi - mf, chi - q, Hs - lam, Hr - lam, N * log_lower(Q(16, 7)) - mf)
        print('direct, equal, cross, source, row, free margins', *(float(v) for v in margin), flush=True)
        assert min(margin) > 0
        assert Q(3, 2) ** 200 < 2 ** 117 and Q(5, 2) ** 250 < 2 ** 331
        assert Q(3, 4) * Q(1, 96) ** 2 - 5 * Q(1, 2 ** 20) > Q(1, 2 ** 14)
        b = (B + q / 2, d / 2, lam / 2)
        w = (f + d / 2 - lam / 2, Uf - lam / 2 + q / 2, f + d / 2 + q / 2)
        assert b[2] + w[0] + b[1] == w[2] + b[1] - q / 2 == f + d < Uf == w[1] + b[2] - q / 2
        assert G + L + 2 * p - d == 2 - k
        tau = (67005, 117771, 100000)
        assert 2 * max(tau) < sum(tau)
        print('b', b, 'w', w, 'tau', tau, 'G+phi', G + phi, flush=True)
        leaves, depth = verify(b, w, tau, G + phi - w[1], depth=36, pr=True)
        print('degree-15 dyadic leaves', leaves, 'max depth', depth, flush=True)
        costs = {'dense': G + phi + L + 2 * p - d, 'inverse': G + L + 2 * p - d, 'left': L + f + 2 * p, 'right': L + f + B + q + 2 * p, 'same': 2 + k - s - ms - mf, 'different': 2 + k - ms - min(chi, s + mf), 'returns': 2 + k - p, 'dictionary': 1 + k + s + Q('.585') * L + Q('.331') * V, 'sparse insertion': 1 + L + q, 'cover': 2 * W + d, 'frames': k + 2 * s, 'read': 2 - p, 'integer prefix filters': 1 + 2 * p}
        for name, val in costs.items():
            print(f'{name:26s} {float(val):.12f}')
        assert max(costs.values()) == Q('1.835489')
        print('PASS')
    return SimpleNamespace(**locals())

four_site_rate_tools = four_site_rate_section()

def kernel_rate_section():
    from fractions import Fraction as Q
    log_lower = four_site_rate_tools.log_lower
    moments = four_site_rate_tools.moments
    P0 = Q('.337313')
    return SimpleNamespace(**locals())

kernel_rate_tools = kernel_rate_section()

def multi_chart_rate_section():
    from fractions import Fraction as Q
    log_lower = four_site_rate_tools.log_lower
    moments = four_site_rate_tools.moments
    delta = Q('.164511')
    v0 = ('.337313', '.1728005', '.17280076', '.0717187', '.28607896', '.06142361', '.379052', '.0082895', '.01452', '1.496325', '2.243713')
    return SimpleNamespace(**locals())

multi_chart_rate_tools = multi_chart_rate_section()

def mc10_chain_rate_section():
    from fractions import Fraction as Q
    from functools import lru_cache
    from itertools import product, combinations, permutations
    log_lower = kernel_rate_tools.log_lower

    @lru_cache(None)
    def upper(x, r):
        """Rational upper bound on x**r. Floating point only proposes the bound."""
        x = Q(x)
        r = Q(r)
        assert x > 0
        if x == 1 or r == 0:
            return Q(1)
        candidate = Q(int(float(x) ** float(r) * 10 ** 7) + 2, 10 ** 7)
        assert log_lower(candidate) > r * (-log_lower(1 / x) if r > 0 else log_lower(x))
        return candidate
    words = tuple(product((0, 1), repeat=4))
    chains = [[(0, 0, 0), (1, 0, 0), (1, 1, 0), (1, 1, 1)], [(0, 1, 0), (0, 1, 1)], [(0, 0, 1), (1, 0, 1)]]
    return SimpleNamespace(**locals())

mc10_chain_rate_tools = mc10_chain_rate_section()

def frame_transfer_rate_section():
    from fractions import Fraction as F
    FRAME = tuple(map(F, ('.337313', '.1728005', '.17280076', '.0717187', '.28607896', '.06142361', '.379052', '.0082895', '.331')))
    Y0, K0, A0, K1, A1 = map(F, ('.09', '.479', '.045', '.59', '.065'))
    return SimpleNamespace(**locals())

frame_transfer_rate_tools = frame_transfer_rate_section()

def kernel_marker_rate_section():
    from fractions import Fraction as Q
    P0 = kernel_rate_tools.P0
    FRAME = frame_transfer_rate_tools.FRAME
    OLD = FRAME + (Q(0), Q(0))
    return SimpleNamespace(**locals())

kernel_marker_rate_tools = kernel_marker_rate_section()

def common_row_rate_section():
    from fractions import Fraction as Q
    many = multi_chart_rate_tools
    ALPHA = Q('.70')
    D0 = many.delta
    KOLD = Q(many.v0[1])
    return SimpleNamespace(**locals())

common_row_rate_tools = common_row_rate_section()

def improved_kernel_rate_section():
    from fractions import Fraction as Q
    previous = kernel_marker_rate_tools
    many = multi_chart_rate_tools
    P, D, L, S, K, PHI, LAM, N2, MS = map(Q, ('.33791715', '.28812908', '.15725015', '.06340057', '.17325010', '.00858360', '.38970765', '.01599264', '.06526468'))
    EPS = Q('.016')
    B = Q('.01645')
    ALPHA = Q('.70')
    D0 = many.delta
    KOLD = Q(many.v0[1])
    NEW = (P, K, L, MS, D, S, LAM, PHI, Q('.331'), EPS, B)

    def stage(a, h, t, u, spec, chi):
        p0, k0, l0, ms0, d0, s0, lam0, phi0, c0, e0, b0 = spec
        C = 1 - (1 + t) * a
        r = (t + u) * a
        assert 0 <= r <= a and C > 0
        p, k, l, ms, d, s, lam, ph, e, j = [C * x for x in (p0, k0, l0, ms0, d0, s0, lam0, phi0, e0, b0)]
        k -= u * a
        l += t * a
        w = 1 - a - p
        low = p - d + a
        f = w - l
        v = 2 * f + d - s
        mf = p - ms - s
        uf = v - mf
        b = l - k + e - r
        q = mf + s - j
        g = uf + b + q
        extra = j - e
        assert min(w - p, s, d - s, p - d, k - e, k - s, b, low, f - lam, mf, uf - f - d, lam) > 0
        assert w + d + low == 1
        assert C * (1 - p0 - l0) == f
        assert b == C * (l0 - k0 + e0)
        assert C * (k0 - e0) - u * a == k - e
        dense = g + ph + l + a + extra + low + p
        assert dense == 2 - C * (k0 - phi0) - t * a
        assert 2 + k - p == 2 - C * (p0 - k0) - u * a
        prices = {'dense': dense, 'full transforms': dense - ph, 'left': l + f + d + low + p + a + extra, 'right': l + f + d + low + p + a + extra + b + q, 'ordinary and phase': 2 + k - p, 'dictionaries': 1 + a + k + s + Q('.585') * l + c0 * v, 'right writes': 1 + a + l + q + extra, 'high coverage': 2 * w + d + a, 'frame choices': k + 2 * s + a, 'all reads': 1 + w + a + r, 'list and reconstruction': 1 + w + a, 'initial projection': 1 + a + p, 'weighted collisions': 2 - p, 'heavy products': 1 - a + h + p, 'heavy reads': 1 + 2 * a, 'small scans': 1 + a, 'original tests': 1 + h, 'prefix filters': 1 + 2 * p}
        if e0:
            assert min(j - e, e, s - j) > 0
            assert p < (1 - D0) * (1 - (f + d) * ALPHA)
            uhit = KOLD if spec == NEW else previous.P0 - D0
            assert uhit * (f + d) > j
            prices.update({'late kernel probes': 2 + a + e - C * chi * ALPHA, 'short support work': 2 + a - D0 - extra, 'weighted hits': 2 + a - p + uhit - extra, 'ordinary kernel hits': 2 + a + e - p})
        return prices
    return SimpleNamespace(**locals())

improved_kernel_rate_tools = improved_kernel_rate_section()

def common_marker_rate_section():
    from fractions import Fraction as Q
    common = common_row_rate_tools
    bridge = improved_kernel_rate_tools
    K1 = frame_transfer_rate_tools.K1

    def change(spec):
        p, d, l, s, k, phi, lam, n2, ms, eps, b, ell = map(Q, spec[:-3])
        return (p, k, l, ms, d, s, lam, phi, Q('.331'), eps, b)

    def endpoint(a, h, t, u, spec, chi):
        table = change(spec) if spec else bridge.previous.OLD
        values = bridge.stage(a, h, t, u, table, chi)
        if spec:
            p, k, l, ms, d, s, lam, phi, coeff, eps, b = table
            C = 1 - (1 + t) * a
            f = 1 - p - l
            assert (1 - common.D0) * (1 - C * (f + d) * common.ALPHA) > p * C
            assert common.KOLD * (f + s) * C > b * C
            assert values['short support work'] == 2 + a - common.D0 - C * (b - eps)
            values['weighted hits'] = 2 + a - C * p + common.KOLD - C * (b - eps)
            assert values['ordinary kernel hits'] == 2 + a + C * (eps - p)
        return values
    return SimpleNamespace(**locals())

common_marker_rate_tools = common_marker_rate_section()

def verify_orbit_markers_section():
    from fractions import Fraction as Q

    def rect(a, b, c):
        x, y, z = sorted([a, b, c], reverse=True)
        assert z > 0
        return x + y + max(0, (x + y) * z - x * y) ** 2 / (4 * x * y * z)

    def audit(title, ledger, bound):
        print(title)
        for k, v in ledger.items():
            print(f'  {k:<37} {float(v):.12f}')
        worst = max(ledger, key=ledger.get)
        print(f'  Largest exact upper bound: {ledger[worst]} ({worst})')
        assert max(ledger.values()) < bound
        return max(ledger.values())
    return SimpleNamespace(**locals())

verify_orbit_markers_tools = verify_orbit_markers_section()

def verify_reference_reduction_section():
    Q = verify_orbit_markers_tools.Q
    rect = verify_orbit_markers_tools.rect

    def estimate(p, x, j):
        top = 1 + p + 2 * x + 2 * p / j
        assert x <= p < 1 and j >= 2
        assert max(3 * x + 4 * p / j, 1 + 3 * x + 2 * p / j) <= top
        return top

    def fit(mu, x, rep, s=Q('1.001')):
        assert x < mu < s - x and 0 <= rep <= x
        gram = rect(mu, s, mu)
        solve = rect(mu - x, mu, mu) + 2 * x
        for a in (Q(0), x / 2, x):
            prod = (s - a) * (mu - a)
            assert a + rect(mu - a, s - a, mu) == s + mu + max(Q(0), prod - mu * (s - mu)) ** 2 / (4 * mu * prod)
            assert a + rect(mu - a, s - a, mu) <= gram
            for t in (Q(0), a / 2, a, (mu + a) / 2, mu):
                block = 2 * t if a >= t else rect(t - a, t, t)
                assert mu - t + block + a + x <= solve
        return {'fresh sorts and short caches': 1 + mu + rep, 'long rows and signed-bit caches': s + mu + rep, 'initial marked long Grams': gram + rep, 'all cut rows and weighted Grams': 2 * mu + 2 * x, 'all marked normal solves': solve, 'survey and cut scores': 4 * x, 'scalar divisions': mu + 3 * x, 'successful tree targets and labels': 1 + x + rep}
    return SimpleNamespace(**locals())

verify_reference_reduction_tools = verify_reference_reduction_section()

def verify_linear_pilot_section():
    Q = verify_orbit_markers_tools.Q
    rect = verify_orbit_markers_tools.rect
    audit = verify_orbit_markers_tools.audit

    def check(r, E, goal, verbose=False):
        r, E, goal = map(Q, (r, E, goal))
        u, y, T, A = (1 - r - E, 3 * r, 1 - E, 2 * r + E)
        assert 0 < r <= E < y and u >= 4 * r and (A < T < 1)
        assert u + r == T and 1 - u + r == A
        assert (1 + y) * (y - E) <= y and 6 * r <= 1
        gram = 2 * r + rect(y - E, 1, y)
        reporter = rect(T, A, 1)
        assert gram == 1 + 5 * r <= 2 - r
        for w in (Q(0), E / 2, E, (E + y) / 2, y):
            partial = 1 + w if w <= E else rect(w - E, 1, w)
            assert partial + y - w + 2 * r <= gram
        for eta in (Q(0), r / 2, r):
            assert 0 < E + eta <= 1 - u and A - E - eta >= r
            assert 1 + u - eta + E + eta == 2 - r
            assert eta + rect(T - eta, A - eta, 1) <= reporter
        costs = {'digit bases, cosets and ranks': 1 + y, 'complete signed Gram products': gram, 'all U and V preparations': 2 * r + 1 + y, 'all decoded Gram tables': 2 * r + 2 * y, 'explicit survivor lists': 2 - u + y, 'greedy covers': 2 - u + y - r, 'selected-name scans': 2 - u + r, 'uncovered cells': 2 - r, 'displacement rank tables': u + 1, 'all hash trials and moments': reporter, 'grouping and selectors': max(1 + T, A + T), 'peeling and true comparisons': 2 - r}
        if verbose:
            print('r E u y T A', *(float(v) for v in (r, E, u, y, T, A)))
            audit('One-level high exit', costs, goal)
            print('PASS nominal maximum', float(max(costs.values())))
        assert max(costs.values()) == max(2 - r, reporter) < goal
        return max(costs.values())
    return SimpleNamespace(**locals())

verify_linear_pilot_tools = verify_linear_pilot_section()

def verify_adaptive_pilot_section():
    Q = verify_orbit_markers_tools.Q
    rect = verify_orbit_markers_tools.rect
    audit = verify_orbit_markers_tools.audit
    fit = verify_reference_reduction_tools.fit
    estimate = verify_reference_reduction_tools.estimate
    highcheck = verify_linear_pilot_tools.check

    def check(d, p, x, goal, verbose=False, *, many_form_check=highcheck):
        d, p, x, goal = map(Q, (d, p, x, goal))
        tau, xi, s = map(Q, ('.020', '.0005', '1.001'))
        g, m = (1 - d, (1 + p) / 2)
        assert p >= 2 * d and d <= x < d + tau and (x <= Q(1, 2) - 2 * d)
        assert x < m < g and s - x > m and (m > x) and (p > x)

        def schedule(a):
            t = min(d, d + tau - a)
            w = (1 - d - t - 2 * a) / 2
            delta = max(xi, p - w + xi)
            assert 0 < t <= d and 1 - p - t <= 1 - 2 * d
            assert 0 < delta < x and 0 < p - delta <= p
            assert 2 * (w - p + delta) >= Q('.001')
            return (t, w, delta)
        grams = []
        if verbose:
            print('d p x', *(float(v) for v in (d, p, x)))
            print('  survey rate, depth, w, changes, weighted long Gram bound')
        for a in (Q(0), tau, x):
            t, w, delta = schedule(a)
            z = (s - a) * (m - a)
            gram = delta + a + rect(m - a, s - a, m)
            assert gram == delta + s + m + max(Q(0), z - m * (s - m)) ** 2 / (4 * m * z)
            if verbose:
                print('     ', *(f'{float(v):.9f}' for v in (a, t, w, delta, gram)))
            grams.append(gram)
        best = rect(1 + x - tau, 2 * d + x, 1 - d - x)
        for a in (tau, (tau + x) / 2, x):
            t, w, D = schedule(a)
            L, C = (2 * d + a, 1 - d - a)
            T, v = (1 + a - tau, a - tau)
            assert T - 1 == v == d - t and T - L == 1 - 2 * d - tau
            assert d < L < g and d < 1 - C < L and (L + C == 1 + d)
            assert T + C == 2 - d - tau and T - d >= C > L
            q = 2 - C - t - T
            assert q == a and q + d == 1 - C
            top = rect(T, L, C)
            assert top <= best
            for eta in (Q(0), d / 2, d):
                assert q + eta <= 1 - C < L
                assert 1 + C - eta + q + eta == 2 - d
                assert eta + rect(T - eta, L - eta, C) <= top
        assert D == schedule(x)[2] and D < x
        for j in range(8):
            eta = Q('.0007') * (2 ** j - 1)
            beta = Q('.001') + 2 * Q('.0007') * (2 ** (j - 1) - 1) if j else Q(0)
            assert x <= p - eta and eta <= beta
        assert eta == Q('.0889')
        led = fit(m, x, D, s)
        led['initial marked long Grams'] = max(grams)
        led.update({'high complete exit': many_form_check(d, x, goal), 'survey, signs, shortest survivor sorts': 2 - d, 'second survivor aggregate errors': 2 + x - (g - d) / 2, 'first prefix reporter': best, 'prefix replay and true comparisons': 2 - d, 'dense pilot tables': 2 - d - tau, 'strong cover and short diagonals': 2 - p, 'strong anchor enumeration': 2 * m, 'all masked estimates and frozen cover': estimate(p, x, 20) + D, 'final occupancy': 1 + m + x, 'exact false-pair visits': 2 + p + x - m, 'short chart labels': 1 + 2 * x, 'ordinary center reads': 1 + x + D, 'terminal direct exceptions': 2 - Q('.001') - 2 * eta})
        if verbose:
            audit('Complete front end without modular listing', led, goal)
        assert max(led.values()) == 2 - d < goal
        if verbose:
            print('PASS FRONT END ONLY', float(max(led.values())), float(goal))
        return (led, D)
    return SimpleNamespace(**locals())

verify_adaptive_pilot_tools = verify_adaptive_pilot_section()

def m02_relaxed_rate_section():
    from fractions import Fraction as Q
    many = multi_chart_rate_tools
    spec = ('.33899700', '.29180287', '.12875905', '.06699975', '.17405900', '.00912150', '.40923345', '.01864232', '.05343977', '.0453', '.04588', '.0319', (66599570, 116710637, 100000000), ('1', '1.490628', '2.2267118'), ())
    bridge = ('.33894950', '.29149339', '.12933350', '.06693370', '.17403345', '.00911800', '.40882410', '.01861245', '.05367819', '.0447', '.04600', '.0319', (66560760, 116691211, 100000000), ('1', '1.49062277', '2.22669146'), ())
    bridge2 = ('.33886280', '.29095058', '.13048100', '.06679970', '.17398095', '.0090997', '.40801435', '.01857574', '.05415445', '.0435', '.04582', '.0319', (66561603, 116692948, 100000000), ('1', '1.49063409', '2.22672718'), ())
    RELAX = Q('.96')
    ALPHA = Q('.76')
    D0 = many.delta
    KOLD = Q(many.v0[1])
    return SimpleNamespace(**locals())

m02_relaxed_rate_tools = m02_relaxed_rate_section()

def mc03_relaxed_rate_section():
    from fractions import Fraction as Q
    rd = common_marker_rate_tools
    ic = m02_relaxed_rate_tools
    delta = Q('.1649375')
    p = Q('.34020')
    p0, k0, l0, ms0, d0, s0, lam0, phi0, c0, eps0, b0 = rd.bridge.previous.OLD
    assert (p0, k0, phi0) == tuple(map(Q, ('.337313', '.1728005', '.0082895')))
    dstar = k0 - phi0
    q0 = p0 - ms0
    f0 = 1 - p0 - l0
    V0 = 2 * f0 + d0 - s0
    B0 = l0 - k0
    assert B0 > 0 and p0 > d0 and (1 - l0 - q0 > p0)
    assert dstar == Q('.164511') and Q(ic.spec[4]) - Q(ic.spec[5]) == delta
    qend = p - delta
    assert qend > delta

    def initial(a, t, u, spec, chi):
        rates = rd.endpoint(a, rd.K1, t, u, spec, chi)
        for field in ['heavy products', 'heavy reads', 'small scans', 'original tests', 'prefix filters']:
            del rates[field]
        if spec in (ic.spec, ic.bridge, ic.bridge2):
            C = 1 - (1 + t) * a
            P, D, L, S, K, PHI, LAM, N2, MS, EPS, B, ELL = map(Q, spec[:-3])
            R = 1 - P - L + D
            assert (1 - ic.D0) * (1 - ic.ALPHA * C * R) > C * (P - ic.RELAX * ic.ALPHA * (D - S))
            assert rates['short support work'] == 2 + a - ic.D0 - C * (B - EPS)
            assert rates['weighted hits'] == 2 + a - C * P + ic.KOLD - C * (B - EPS)
            rates['late kernel probes'] = 2 + a + C * (EPS - ic.ALPHA * chi)
        return rates

    def aggregate(items):
        items = list(items)
        fields = sorted(set().union(*[set(row) for row in items]))
        return {f: max((row[f] for row in items if f in row)) for f in fields}
    return SimpleNamespace(**locals())

mc03_relaxed_rate_tools = mc03_relaxed_rate_section()

def mc04_restarted_rate_section():
    from fractions import Fraction as Q
    from itertools import combinations
    old = mc03_relaxed_rate_tools
    fit = verify_reference_reduction_tools.fit
    estimate = verify_reference_reduction_tools.estimate
    rect = verify_reference_reduction_tools.rect
    pilot = verify_adaptive_pilot_tools.check
    D = Q(1, 6)
    goal = 2 - D
    mid = Q('.13')
    s = Q('1.001')
    xi = Q('.0005')
    eta_step = Q('.0007')
    r1 = (Q('.36'), mid, Q('.01'))
    r2 = (Q(1, 3), D, Q('.02'))
    small = Q('.01')
    switch = Q('.06')
    ceilq = Q('.35')
    top = Q('.332')
    end = Q('.18')
    p0, l0, d0, s0, q0, phi0, c0, V0 = (old.p0, old.l0, old.d0, old.s0, old.q0, old.phi0, old.c0, old.V0)
    dstar = old.dstar
    assert end > D and goal == Q(11, 6)

    def front(config):
        p, x, tau = config
        g, m = (1 - D, (1 + p) / 2)
        assert p >= 2 * D and tau < x < D + tau and (x <= Q(1, 2) - 2 * D)
        assert x < m < g and s - x > m and (p > x) and (p + x < 1)
        grams = []
        for a in (Q(0), tau, x):
            t = min(D, D + tau - a)
            w = (1 - D - t - 2 * a) / 2
            B = max(xi, p - w + xi)
            assert 0 < t <= D and 1 - p - t <= 1 - 2 * D and (1 - t > m)
            assert 0 < B < x and 0 < p - B <= p and (2 * (w - p + B) >= Q('.001'))
            z = (s - a) * (m - a)
            gram = B + a + rect(m - a, s - a, m)
            assert gram == B + s + m + max(Q(0), z - m * (s - m)) ** 2 / (4 * m * z)
            grams.append(gram)
            if a < tau:
                continue
            L, C = (2 * D + a, 1 - D - a)
            T, v = (1 + a - tau, a - tau)
            assert T - 1 == v == D - t and T - L == 1 - 2 * D - tau > 0
            assert D < L < g and D < 1 - C < L and (L + C == 1 + D)
            assert T + C == 2 - D - tau and T - D >= C > L
            q = 2 - C - t - T
            assert q == a and q + D == 1 - C
            for j in (Q(0), D / 2, D):
                assert q + j <= 1 - C < L and 1 + C - j + q + j == 2 - D
                assert j + rect(T - j, L - j, C) <= rect(T, L, C)
        assert m + B < 1 and p - B - eta_step * 127 > 0
        for j in range(8):
            eta = eta_step * (2 ** j - 1)
            beta = Q('.001') + 2 * eta_step * (2 ** (j - 1) - 1) if j else Q(0)
            assert x <= p - eta and eta <= beta
        led = fit(m, x, B, s)
        led.update({'initial marked long Grams': max(grams), 'survey, signs, shortest survivor sorts': 2 - D, 'second survivor aggregate errors': 2 + x - (g - D) / 2, 'first prefix reporter': rect(1 + x - tau, 2 * D + x, 1 - D - x), 'prefix replay and true comparisons': 2 - D, 'dense pilot tables': 2 - D - tau, 'strong cover and short diagonals': 2 - p, 'strong anchor enumeration': 2 * m, 'all masked estimates and frozen cover': estimate(p, x, 20) + B, 'final occupancy': 1 + m + x, 'exact false-pair visits': 2 + p + x - m, 'short chart labels': 1 + 2 * x, 'ordinary center reads': 1 + x + B, 'terminal direct exceptions': 2 - Q('.001') - 2 * eta})
        assert max(led.values()) == goal
        print('front', tuple(map(float, config)), 'change exponent', float(B))
        for k, v in led.items():
            print(' ', k, float(v))
        if config == r2:
            ref, beta = pilot(D, p, x, Q('1.834'), False, many_form_check=lambda d, x, g: 0)
            del ref['high complete exit']
            assert led == ref and B == beta
        return B

    def vertices(lo, hi, t):
        A, B = (Q(0), top / p0) if t is None else (1 + t, Q(1))
        gslope = 1 - dstar
        lines = [(1, 0, lo), (1, 0, hi), (0, 1, end / p0), (A, 1, B), (1, p0 - phi0, 2 * D), (2, gslope, 1 - D), (1, gslope - p0 + phi0, 1 - 3 * D)]
        out = set()
        for (u, v, w), (j, k, l) in combinations(lines, 2):
            det = u * k - v * j
            if not det:
                continue
            a = Q(w * k - l * v, det)
            z = Q(u * l - j * w, det)
            if lo <= a <= hi and end / p0 <= z <= B - A * a:
                out.add((a, z))
        assert all(((a, z) in out for a in (lo, hi) for z in (end / p0, B - A * a)))
        return sorted(out)

    def later(a, z, t):
        p, beta = (Q('.36'), a)
        assert a <= D
        m = 1 - a
        q = z * p0
        Qnext = top if t is None else (1 - (1 + t) * a) * p0
        diff = ceilq - top if t is None else Q(0)
        assert D < end <= q <= Qnext <= ceilq and 0 <= diff <= Q('.018')
        assert p + a - beta >= max(2 * D + phi0 + diff, end + D)
        R = m - z
        G = m - D - z * (1 - dstar)
        r = min(a, 2 * D - z * (p0 - phi0))
        J = min(G, r)
        k = D + z * phi0 - r
        l = R + z * l0
        srate = z * s0
        W = m - q
        F = 1 - W - z * d0
        assert 0 <= J <= G and 0 <= J <= r <= a <= D
        assert 0 < k < l and G >= 0 and (R >= 0) and (F > 0)
        assert l - k == z * old.B0 + G + r
        assert l + z * old.f0 == W and m > q
        assert 2 - 2 * a - D == z * (2 - dstar) + R + G
        assert 2 - q + r - J <= goal
        price = {}
        if r == a:
            price['probes by hit count'] = 2 - p + beta + k + diff
        if r == 2 * D - z * (p0 - phi0):
            price['probes by all requests'] = 2 + k - q
            assert k == q - D
        price.update({'complete products': a + z * (2 - dstar) + R + G + (1 - m), 'transforms': goal - z * phi0, 'raw high points': a + 2 * W + z * d0, 'sparse right writes': a + m + l + z * q0, 'maps and frames': a + k + 2 * srate, 'compatibility expectation': a + W + z * d0 + k + srate, 'target and source scans': a + 1 + k + srate, 'empty compatibility lookups': a + m + k + srate + l, 'phase dictionaries': a + 1 + k + srate + Q('.585') * l + c0 * z * V0, 'full marked reads': 2 - q + r - J, 'digit routing and peeling': 2 - q, 'quotient-row preparation': a + G + r, 'projection trials': a + 1 + q, 'within-source scans': 2 - q, 'all true reports': 2 - p + beta, 'terminal products': 2 - p + beta + end - a, 'terminal reads': 1 + 2 * a, 'terminal scans': 1 + a})
        return price

    def audit():
        B1, B2 = (front(r1), front(r2))
        assert B1 == Q(583, 6000) and B2 == Q(563, 6000)
        assert r2[0] + mid - B2 >= Q('.36') and r1[0] == Q('.36')
        assert 1 + small + ceilq <= goal and 2 - end <= goal
        assert old.p0 > top
        h = Q('.50')
        rows = [(Q(0), small, None, None), (small, switch, h, h), (switch, D, Q('.26'), Q('.25'))]
        for lo, hi, t, u in rows:
            if t is not None:
                first = old.aggregate((old.initial(a, t, u, None, Q(0)) for a in (lo, hi)))
                print('ordinary first interval', float(lo), float(hi), max(first, key=first.get), float(max(first.values())))
                assert max(first.values()) <= goal
            pts = vertices(lo, hi, t)
            vals = old.aggregate((later(a, z, t) for a, z in pts))
            print('coarser interval', float(lo), float(hi), 'vertices', len(pts), 'min G', float(min((1 - a - D - z * (1 - dstar) for a, z in pts))))
            for k, v in vals.items():
                print(' ', k, float(v))
            assert max(vals.values()) <= goal
        print('PASS OUTSIDE FIRST CHART', float(goal))
    return SimpleNamespace(**locals())

mc04_restarted_rate_tools = mc04_restarted_rate_section()

def mc05_variable_rate_section():
    uniform = mc04_restarted_rate_tools
    old = uniform.old
    rd = old.rd
    return SimpleNamespace(**locals())

mc05_variable_rate_tools = mc05_variable_rate_section()

def width_verify_section():
    Q = verify_hybrid8_tools.Q
    p, k, L, ms, d, s, x, phi, y, lam = map(Q, ('.3243404', '.16494', '.3251102', '.13493272', '.18892749', '.03078359', '.16017', '.0055398', '2.21426', '.19712194'))
    mf = p - s - ms
    B = L - k - x
    q = mf + s
    b = (B + q / 2, d / 2, lam / 2)
    return SimpleNamespace(**locals())

width_verify_tools = width_verify_section()

def width_cells_section():
    d = width_verify_tools.d
    x = width_verify_tools.x
    y = width_verify_tools.y
    b = width_verify_tools.b
    D = 10 ** 15

    class I:
        __slots__ = ('lo', 'hi')

        def __init__(self, a, b=None):
            self.lo = D * a // 1
            self.hi = -(-D * (a if b is None else b) // 1)

        @classmethod
        def it(cls, a, b):
            x = object.__new__(cls)
            x.lo = a
            x.hi = b
            return x

        def l(self):
            return I.it(self.lo, self.lo)

        def h(self):
            return I.it(self.hi, self.hi)

        def __neg__(self):
            return I.it(-self.hi, -self.lo)

        def __add__(self, y):
            y = asI(y)
            return I.it(self.lo + y.lo, self.hi + y.hi)
        __radd__ = __add__

        def __sub__(self, y):
            return self + -y

        def __rsub__(self, y):
            return -self + y

        def __mul__(self, y):
            y = asI(y)
            a, b, c, d = (self.lo, self.hi, y.lo, y.hi)
            lows = (a * c, a * d, b * c, b * d)
            return I.it(min(lows) // D, -(-max(lows) // D))
        __rmul__ = __mul__

        def __truediv__(self, y):
            y = asI(y)
            assert y.lo > 0
            return self * I.it(D ** 2 // y.hi, -(-D ** 2 // y.lo))

        def __rtruediv__(self, y):
            return asI(y) / self

        def __pow__(self, n):
            if n == 2:
                return I.it(0 if self.lo <= 0 <= self.hi else min(self.lo ** 2, self.hi ** 2) // D, -(-max(self.lo ** 2, self.hi ** 2) // D))
            return self * self ** (n - 1) if n >= 3 else self if n == 1 else I(1)

        def __repr__(self):
            return f'[{self.lo / D:.9f}, {self.hi / D:.9f}]'

    def asI(x):
        return x if type(x) == I else I(x)
    Cyc = ((0, 1, 2), (1, 2, 0), (2, 0, 1))
    return SimpleNamespace(**locals())

width_cells_tools = width_cells_section()

def line_verify_section():
    from fractions import Fraction as Q
    from math import prod, lcm
    I = width_cells_tools.I
    D = width_cells_tools.D
    Cyc = width_cells_tools.Cyc
    poly = verify_marker_tools.poly
    ORIGIN = verify_marker_tools.ORIGIN
    PAIRS = verify_marker_tools.PAIRS
    substitution = verify_marker_tools.substitution

    def descend(points, v, i, j):
        child = tuple((tuple((x + y for x, y in zip(row, points[i]))) if k == j else tuple((2 * x for x in row)) for k, row in enumerate(points)))
        y = tuple((sum((v[k] * w for k, w in row)) for row in substitution(15, i, j)))
        return (child, y)
    return SimpleNamespace(**locals())

line_verify_tools = line_verify_section()

def clipped_fast_section():
    lcm = line_verify_tools.lcm
    I = line_verify_tools.I
    D = line_verify_tools.D
    Cyc = line_verify_tools.Cyc

    def local_bounds(tri, tau):
        den = 1
        for pt in tri:
            for el in pt:
                den = lcm(den, el.denominator)
        a = [[int(den * el) for el in pt] for pt in tri]
        b = [[den - el for el in pt] for pt in a]
        nums = [[] for _ in range(3 + 3 + 2 + 1 + 3 + 3)]
        from itertools import combinations_with_replacement as cr

        def coeffs(pp):
            D = E = 0
            P = [0] * 3
            for i, j, k in Cyc:
                r, s, t = (pp[i], pp[j], pp[k])
                D += b[r][0] * (b[s][1] * b[t][2] + b[t][1] * b[s][2])
                E += 2 * a[r][0] * (a[s][1] * a[t][2] + a[t][1] * a[s][2])
                for h, u, v in Cyc:
                    P[h] += den * a[r][h] * (b[s][h] + b[t][h])
            assert D > 0
            T = [2 * x - E for x in P]
            G = sum((x * y for x, y in zip(tau, T)))
            assert G > 0
            yield from ((v, D) for v in [*P, *T, E, P[0] - P[2], P[1] - E])
            yield from ((x * y, G) for x, y in zip(tau, T))
            yield from (((sum(tau) - 2 * y) * D, 2 * G) for y in tau)

        def cover(vals):
            return I.it(min((x * D // y for x, y in vals)), max((-(-x * D // y) for x, y in vals)))
        polys = [list(coeffs(pp)) for pp in cr(range(3), 3)]
        d = [cover(v) for v in zip(*polys)]
        return (d[:3], d[3:6], d[6], d[7], d[8], d[9:12], d[12:])
    return SimpleNamespace(**locals())

clipped_fast_tools = clipped_fast_section()

def disk_verify_section():
    Q = line_verify_tools.Q
    lcm = line_verify_tools.lcm
    I = line_verify_tools.I
    D = line_verify_tools.D
    poly = line_verify_tools.poly
    ORIGIN = line_verify_tools.ORIGIN
    PAIRS = line_verify_tools.PAIRS
    descend = line_verify_tools.descend
    local_bounds = clipped_fast_tools.local_bounds
    return SimpleNamespace(**locals())

disk_verify_tools = disk_verify_section()

def local_run_section():
    from pathlib import Path
    import sys, ctypes, subprocess, tempfile
    from functools import lru_cache
    Q = disk_verify_tools.Q
    lcm = disk_verify_tools.lcm
    poly = disk_verify_tools.poly
    local_bounds = disk_verify_tools.local_bounds
    ORIGIN = disk_verify_tools.ORIGIN
    PAIRS = disk_verify_tools.PAIRS
    descend = disk_verify_tools.descend
    I = disk_verify_tools.I
    D = disk_verify_tools.D
    Z = ctypes.c_int64

    def arr(v):
        data = tuple(v)
        assert all((type(u) == int and -4 * 10 ** 18 <= u <= 4 * 10 ** 18 for u in data))
        return (Z * len(data))(*data)

    def val(u):
        f = Q(u) * D
        assert f.denominator == 1
        return f.numerator

    @lru_cache(None)
    def params(mu):
        cap, a, b, pos, neg = mu
        out = [val(cap)]
        for tilt, parts in ((a, pos), (b, neg)):
            assert Q(parts[0][0]) == 0 and Q(parts[-1][1]) == 1
            assert all((Q(l[1]) == Q(r[0]) for l, r in zip(parts, parts[1:])))
            assert 0 < len(parts) <= 100
            out.extend((val(tilt), len(parts)))
            for l, r, tau in parts:
                assert 0 <= Q(l) < Q(r) <= 1
                out.extend((val(r), val(tau)))
        return arr(out)

    @lru_cache(None)
    def engine(name):
        with tempfile.TemporaryDirectory() as path:
            tmp = Path(path)
            for file in ('exact.hpp', name + '.cpp'):
                (tmp / file).write_text(KERNELS[file])
            so = tmp / 'kernel.so'
            subprocess.run(['g++', '-std=c++17', '-Wall', '-Wextra', '-O3', '-fPIC', '-shared', str(tmp / (name + '.cpp')), '-o', str(so)], check=True)
            lib = ctypes.CDLL(str(so))
        fn = lib.verify_cell
        fn.argtypes = [ctypes.POINTER(Z), ctypes.POINTER(Z)]
        fn.restype = Z
        return fn

    def args_for(tri, tau, b, w, P, r):
        s, t, e, X, d1, m, B = local_bounds(tri, tau)
        assert min((u.lo for u in B)) > 0
        F = sum((a * a / x for a, x in zip(w, m)))
        C = (((I(P) - sum((a * u for a, u in zip(b, s)))) * 2 + 1) * r / F).h()
        assert C.lo > 0
        return (s, t, e, X, d1, m, B, C)

    def packed(bounds):
        s, t, e, X, d1, m, B, C = bounds
        data = arr((x for y in [*s, *t, e, X, d1, *m, *B, C] for x in [y.lo, y.hi]))
        assert len(data) == 32
        return data

    def solve(b, w, tau, P, depth=30, mus=(), mn=12, pr=True, name='disk', step=0):
        H = lcm(*(u.denominator for u in (*b, *w, P)))
        b1 = [int(z * H) for z in b]
        w1 = [int(z * H) for z in w]
        g = int((P - w[1]) * H)
        v = poly(b1, w1, tau, g)
        v2 = poly(b1, w1, tau, g + H)
        q = tuple((y - x for x, y in zip(v, v2)))
        assert min(q) >= 0 and max(q) > 0
        todo = [(ORIGIN, v, q, 0)]
        best = 10 ** 6 * D
        count = closed = dep = 0
        fn = engine(name)
        parameters = [params(mu) for mu in mus]
        while todo:
            points, v, q, h = todo.pop()
            dep = max(dep, h)
            if min(v) >= 0:
                closed += 1
                continue
            if h >= mn and min(q) > 0:
                r = max((Q(-x, y) for x, y in zip(v, q) if x < 0))
                tri = tuple((tuple((Q(t, 2 ** h) for t in x)) for x in points))
                try:
                    box = args_for(tri, tau, b, w, P, r)
                except AssertionError:
                    box = None
                if box is not None:
                    data = packed(box)
                    ans = next((val for par in parameters if (val := fn(data, par)) > D), None)
                    if ans is not None:
                        best = min(ans, best)
                        count += 1
                        if step and count % step == 0:
                            print('progress', count, closed, dep, best / D, flush=True)
                        continue
            if h == depth:
                print('failed after', closed, count, 'leaves, depth', h, 'on', points, 'r', float(r), flush=True)
                raise AssertionError('unresolved triangle')
            i, j = max(PAIRS, key=lambda p: sum(((x - y) ** 2 for x, y in zip(points[p[0]], points[p[1]]))))
            for a, c in ((i, j), (j, i)):
                child, y = descend(points, v, a, c)
                _, z = descend(points, q, a, c)
                todo.append((child, y, z, h + 1))
        if pr:
            print('closed, angle certificates, depth, min ratio', closed, count, dep, best / D)
        return (closed, count, dep, best)
    return SimpleNamespace(**locals())

local_run_tools = local_run_section()

def full_verify_section():
    D = local_run_tools.D
    solve = local_run_tools.solve
    POS = ((0, '.28', '.020'), ('.28', '.49', '.047'), ('.49', '.67', '.066'), ('.67', '.85', '.086'), ('.85', 1, '.090'))
    NEG = ((0, '.15', '-.009'), ('.15', '.31', '.023'), ('.31', '.50', '.048'), ('.50', '.75', '.069'), ('.75', 1, '.082'))
    mus0 = (('1.69', '.123', '.193', POS, NEG),)
    exact_solve = local_run_tools.solve

    def solve(b, w, tau, P, depth=30, mus=mus0, mn=12, pr=True, step=0):
        return exact_solve(b, w, tau, P, depth, mus, mn, pr, 'full', step)
    return SimpleNamespace(**locals())

full_verify_tools = full_verify_section()

def p05_child_rate_section():
    from fractions import Fraction as Q
    from functools import lru_cache
    from math import comb
    line = full_verify_tools
    old = multi_chart_rate_tools
    log_lower = old.log_lower
    D0 = Q('.16504')
    KOLD = Q('.172273')
    nu = Q('.484751')
    omega = Q('.48385')
    r1 = Q('.341')
    v0 = ('.337313', '.172273', '.17280076', '.0717187', '.28607896', '.06142361', '.379052', '.007233', '.01452', '1.496325', '2.243713')
    v1 = ('.348019', '.007279', '.0081672', '.0033896', '.3480185', '.0811076', '.494070', '.007539', '.02040875', '1.489554', '2.222735')

    @lru_cache(None)
    def certify(v, tau, r):
        p, k, L, ms, d, s, lam, phi, n2, y2, y3 = map(Q, v)
        f = 1 - p - L
        V = 2 * f + d - s
        mf = p - ms - s
        q = mf + s
        B = L - k
        UF = V - mf
        G = UF + B + q
        N = V / 4
        n3 = (f - N - n2) / 2
        n = (N - n2 - n3, n2, n3)
        assert min(*n, p - d, d - s, ms, mf, B, UF - f - d, f - lam, k) > 0
        assert sum(n) == N and sum((i * v for i, v in enumerate(n, 1))) == f
        T = old.moments()
        Y = (Q(1), y2, y3)
        psi = N * log_lower(Q(8, 5))
        chi = sum((n[i] * log_lower(Y[i] * N / sum((T[i + 1, j + 1] * Y[j] * n[j] for j in range(3)))) for i in range(3)))

        def ent(i):
            return sum((Q(comb(i, j), 2 ** i) * log_lower(Q(2 ** i, comb(i, j))) for j in range(i + 1)))
        margins = {'centered': L * log_lower(Q(4, 3)) - ms, 'psi': psi - mf, 'chi': chi - q, 'Hs': sum((n[i] * ent(i + 1) for i in range(3))) - lam, 'Hr': sum((n[i] * ent(3 - i) for i in range(3))) - lam, 'free': N * log_lower(Q(16, 7)) - mf}
        print('n_i', *(float(a) for a in n), 'q', float(q), 'V', float(V))
        print('margins', *(name + ' ' + str(float(a)) for name, a in margins.items()))
        assert min(margins.values()) > Q('1e-8')
        assert Q(3, 2) ** 200 < 2 ** 117 and Q(5, 2) ** 250 < 2 ** 331
        assert Q(3, 4) * Q(1, 96) ** 2 - 5 * Q(1, 2 ** 20) > Q(1, 2 ** 14)
        b = (B + q / 2, d / 2, lam / 2)
        w = (f + d / 2 - lam / 2, UF + q / 2 - lam / 2, f + d / 2 + q / 2)
        assert b[2] + w[0] + b[1] == w[2] + b[1] - q / 2 == f + d < UF == w[1] + b[2] - q / 2
        assert G + L + 2 * p - d == 2 - k and 2 * max(tau) < sum(tau)
        D = D0 - nu * r
        assert k - phi >= D and p - k - r >= D
        assert k <= KOLD - omega * r
        assert k >= D and p > k
        assert 1 - L - q > p and d < p and (1 - L - s > 2 * p)
        assert p + D < 1 and r + D < 1 and (r + k + s + D < 1)
        extras = {'first dictionary': 1 + k + s + Q('.585') * L + Q('.331') * V, 'extension dictionary': 1 + D + Q('.585'), 'frame selection': k + 2 * s, 'projection': 1 + p, 'histogram scan': 1 + r + k + s, 'high histogram': 1 + k + s}
        assert max(extras.values()) <= 2 - D
        print('r', float(r), 'first/second', float(k - phi), float(p - k - r), 'required', float(D), 'terminal K', float(k))
        print('other prices', *(name + ' ' + str(float(a)) for name, a in extras.items()), flush=True)
        closed, count, dep, best = line.solve(b, w, tau, G + phi, depth=27)
        assert count > 0 and best > line.D
        return True

    @lru_cache(None)
    def run():
        assert Q(0) < D0 / nu < r1 < 1 and KOLD - omega * r1 > 0
        assert D0 + (1 - nu) * r1 < 1
        certify(v0, (67005, 117771, 100000), Q(0))
        certify(v1, (66746346, 116432129, 100000000), r1)
        print('PASS G04 child', *(float(x) for x in (D0, nu, KOLD, omega, D0 / nu)))
        return True
    return SimpleNamespace(**locals())

p05_child_rate_tools = p05_child_rate_section()

def p05_support_rate_section():
    from fractions import Fraction as Q
    from functools import lru_cache
    from itertools import combinations, product
    from collections import Counter, defaultdict
    from math import comb
    chain = mc10_chain_rate_tools
    mc = mc05_variable_rate_tools
    child = p05_child_rate_tools
    D0 = p05_child_rate_tools.D0
    KOLD = p05_child_rate_tools.KOLD
    nu = p05_child_rate_tools.nu
    omega = p05_child_rate_tools.omega
    log_lower = chain.log_lower
    upper = chain.upper
    XI = Q('.904')
    ALPHA = Q('.739')
    RELAX = Q('.5')
    S = (1, 2, 3)
    T = range(4)
    data = {(0, 0): [103197, 99424, 91382, 98070, 88223, 125843, 130055, 90934, 126256, 125513, 111906, 115727, 108712, 90461, 108712, 124861, 107291, 102143, 94167, 107241, 167784, 294411], (0, 1): [91863, 83573, 80108, 86930, 72913, 137325, 136862, 80928, 182368, 174979, 136196, 152184, 103293, 83330, 103293, 120095, 101614, 94706, 87808, 101174, 173000, 302271], (1, 0): [97192, 95704, 97317, 97571, 97008, 111468, 110761, 97337, 125245, 127374, 95487, 95487, 92922, 110781, 108970, 109641, 90787, 109641, 126597, 108412, 103367, 95270, 108882, 168898, 295610]}
    data[1, 1] = data[1, 0]

    def row_groups(o, j):
        if j == 1 and (not o):
            return ((1, 2, 3),)
        return tuple(((x,) for x in range(j, 4)))

    def entry(o, j, w, side):
        if not side:
            parts = [range(j), range(j, 4)]
        elif j == 3:
            return (int(w[:3] not in chain.chains[0]), min(sum(w), 4 - sum(w)))
        else:
            parts = [(*D, *((h,) if h < j else ())) for h, D in enumerate(row_groups(o, j))]
        vals = tuple((sum((w[x] for x in D)) for D in parts))
        return min(vals, tuple((len(D) - a for D, a in zip(parts, vals))))

    @lru_cache(None)
    def tables(o, l):
        items = iter((Q(x, 100000) for x in data[o, l]))
        A = {}
        M = {}
        for side, j in product((0, 1), S):
            cnt = Counter((entry(o, j, w, side) for w in chain.words))
            M[side, j] = Q(0)
            for t, h in enumerate(sorted(cnt)):
                x = Q(1) if t == 0 else next(items)
                A[side, j, h] = x
                M[side, j] += Q(cnt[h], 16) * log_lower(x)
        Y = {j: Q(1) if j == 1 else next(items) for j in S}
        assert next(items, None) is None
        return (A, Y, M)

    @lru_cache(None)
    def atoms(o, l, i, j):
        A, _, _ = tables(o, l)
        B = set(range(j))
        groups = row_groups(o, j)
        out = Counter()
        for pos in combinations(T, i):
            I = set(pos)
            v = len(B - I)
            u = len(I - B)
            common = [set(G) - I for G in groups]
            free = [sorted(set(G) & I) for G in groups]
            match = {t for t, G in enumerate(free) if t in I & B and G}
            assert len(match) <= 1
            cnt = Counter()
            events = defaultdict(dict)
            for w in chain.words:
                W = tuple((sum((w[t] for t in g)) for g in common))
                c = 1
                for h, G in zip(W, common):
                    c *= comb(len(G), h)
                if j == 3:
                    C = next((h for h in chain.chains if w[:3] in h))
                    fixed = tuple((z for z in C if (u or z == w[:3]) and all((z[t] == w[t] for t in B - I))))
                    L = len(fixed)
                    assert 1 <= L <= 3
                    label = (fixed.index(w[:3]) + u * w[3],)
                else:
                    fixed = tuple((w[t] for t in sorted(B - match)))
                    L = 2 ** len(match)
                    label = []
                    for h, G in enumerate(free):
                        if not G:
                            continue
                        vec = [w[t] for t in G]
                        if h in match:
                            vec[0] += w[h]
                        label.extend((sum(vec),) if l else vec)
                    label = tuple(label)
                key = (fixed, W, c, L)
                raw = tuple((w[t] for t in (*sorted(I), *sorted(set(T) - I))))
                hist = (entry(o, i, raw, 0), entry(o, j, w, 1))
                assert events[key].setdefault(label, hist) == hist
                cnt[key] += 1
            for key, info in events.items():
                c, L = key[-2:]
                assert cnt[key] == c * L * 2 ** u
                H = sum((A[0, i, h] * A[1, j, r] for h, r in info.values()))
                out[v, c, L, H] += Q(c * L, 2 ** (4 - u) * comb(4, i))
        assert sum(out.values()) == 1
        return out

    @lru_cache(None)
    def matrix(o, l, xi):
        r = xi * nu + (1 - xi) * (1 - omega)
        g = -D0 * xi + KOLD * (1 - xi)
        h = (1 - xi) * omega - xi * nu
        return {(i, j): sum((pr * upper(c, g) * upper(L, h) * upper(P, r) / 2 ** v for (v, c, L, P), pr in atoms(o, l, i, j).items())) for i, j in product(S, repeat=2)}

    def value(ns, o, l, xi):
        n = dict(zip(S, ns))
        _, Y, vals = tables(o, l)
        mean = sum((n[i] * vals[side, i] for side, i in product((0, 1), S)))
        T = matrix(o, l, xi)
        r = xi * nu + (1 - xi) * (1 - omega)
        return r * mean + sum((n[i] * log_lower(sum(ns) * Y[i] / sum((T[i, j] * Y[j] * n[j] for j in S))) for i in S))

    def observation(ns, frac):
        n1, n2, n3 = ns
        H3 = Q(3) - Q(3, 4) * -log_lower(Q(1, 3))
        entropy = n1 * H3 + n2 * Q('1.5') + n3
        extra = frac * n1 * Q(3, 4) * log_lower(Q(3)) + n2 / 2
        bits = 2 * frac * n1 + n2
        return (entropy, extra, bits)

    @lru_cache(None)
    def profiles(spec, frac, alpha):
        P, d, L, s, kap, phi, lam, n2, ms, eps, b, ell = map(Q, spec[:12])
        frac = Q(frac)
        alpha = Q(alpha)
        f = 1 - P - L
        R = f + d
        V = 2 * f + d - s
        N = V / 4
        n3 = (f - N - n2) / 2
        ns = (N - n2 - n3, n2, n3)
        ent, extra, bits = observation(ns, frac)
        gaps = [ent + extra - f, bits - ell, ent - f + ell, s - ell]
        print('P03 entropy margins', *(float(x) for x in gaps))
        assert min(gaps) > Q('1e-7')
        pairs = n2
        assert pairs / 2 + Q('1e-5') < ell
        assert N + pairs + n3 + Q('1e-5') < f - ell
        assert min(ns) > 0 and 0 < frac < 1 and (0 < alpha < 1)
        assert (1 - D0) * (1 - R * alpha) > P - RELAX * (d - s) * alpha
        assert 1 - D0 > P and b > eps > 0
        assert P - ms > D0 * R + b
        beta = {}
        for xi in (XI, Q(0), Q(1)):
            vals = []
            for l in (0, 1):
                tilt = (1 - frac) * value(ns, 0, l, xi) + frac * value(ns, 1, l, xi)
                vals.append(tilt - D0 * R * xi + (KOLD * R - l * (d - s)) * (1 - xi))
            lo = vals[0] * (1 - RELAX) + vals[1] * RELAX
            beta[xi] = min(lo, vals[1]) if xi == XI else lo if xi == 0 else vals[1]
        print('P03', 'mixed, shortest, full', *(float(v) for v in beta.values()))
        return beta

    def validate(spec, frac, alpha):
        """Only the local MC10 hypotheses. The comparison with price uses prices()."""
        return min(profiles(spec, frac, alpha).values())
    return SimpleNamespace(**locals())

p05_support_rate_tools = p05_support_rate_section()

def p07_split_rate_section():
    Q = p05_support_rate_tools.Q
    lru_cache = p05_support_rate_tools.lru_cache
    comb = p05_support_rate_tools.comb
    combinations = p05_support_rate_tools.combinations
    Counter = p05_support_rate_tools.Counter
    defaultdict = p05_support_rate_tools.defaultdict
    chain = p05_support_rate_tools.chain
    T = p05_support_rate_tools.T
    S = p05_support_rate_tools.S
    product = p05_support_rate_tools.product
    tables = p05_support_rate_tools.tables
    entry = p05_support_rate_tools.entry
    row_groups = p05_support_rate_tools.row_groups
    upper = p05_support_rate_tools.upper
    log_lower = p05_support_rate_tools.log_lower
    D0 = p05_support_rate_tools.D0
    KOLD = p05_support_rate_tools.KOLD
    nu = p05_support_rate_tools.nu
    omega = p05_support_rate_tools.omega
    ALPHA = p05_support_rate_tools.ALPHA
    RELAX = p05_support_rate_tools.RELAX
    mc = p05_support_rate_tools.mc
    child = p05_support_rate_tools.child
    observation = p05_support_rate_tools.observation
    prev = p05_support_rate_tools

    @lru_cache(None)
    def paired(o, i, j):
        B = set(range(j))
        groups = row_groups(o, j)
        out = Counter()
        for pos in combinations(T, i):
            I = set(pos)
            v = len(B - I)
            u = len(I - B)
            common = [set(G) - I for G in groups]
            free = [sorted(set(G) & I) for G in groups]
            match = {t for t, G in enumerate(free) if t in I & B and G}
            assert len(match) <= 1
            cnt = Counter()
            merge = defaultdict(dict)
            events = defaultdict(lambda: [dict(), dict()])
            for w in chain.words:
                W = tuple((sum((w[t] for t in g)) for g in common))
                c = 1
                for h, G in zip(W, common):
                    c *= comb(len(G), h)
                if j == 3:
                    C = next((h for h in chain.chains if w[:3] in h))
                    fixed = tuple((z for z in C if (u or z == w[:3]) and all((z[t] == w[t] for t in B - I))))
                    L = len(fixed)
                    labels = 2 * [(fixed.index(w[:3]) + u * w[3],)]
                else:
                    fixed = tuple((w[t] for t in sorted(B - match)))
                    L = 2 ** len(match)
                    labels = [[], []]
                    for h, G in enumerate(free):
                        if not G:
                            continue
                        vec = [w[t] for t in G]
                        if h in match:
                            vec[0] += w[h]
                        labels[0].extend(vec)
                        labels[1].append(sum(vec))
                key = (fixed, W, c, L)
                raw = tuple((w[t] for t in (*sorted(I), *sorted(set(T) - I))))
                hist = (entry(o, i, raw, 0), entry(o, j, w, 1))
                for l in (0, 1):
                    assert events[key][l].setdefault(tuple(labels[l]), hist) == hist
                assert merge[key].setdefault(tuple(labels[0]), tuple(labels[1])) == tuple(labels[1])
                cnt[key] += 1
            for key, info in events.items():
                c, L = key[-2:]
                assert cnt[key] == c * L * 2 ** u
                mass = Counter(merge[key].values())
                assert set(mass) == set(info[1])
                assert all((info[0][e] == info[1][q] for e, q in merge[key].items()))
                assert sum(mass.values()) == len(info[0])
                hist = tuple(sorted(((mass[q], h, r) for q, (h, r) in info[1].items())))
                out[v, c, L, hist] += Q(c * L, 2 ** (4 - u) * comb(4, i))
        assert sum(out.values()) == 1
        return out
    return SimpleNamespace(**locals())

p07_split_rate_tools = p07_split_rate_section()

def p09_data_section():
    channels = {'A': (((99609, 391), (99609, 391), (95539, 4461), (94481, 5519), (94481, 5519), (93190, 6810), (6810, 93190), (5519, 94481), (5519, 94481), (4461, 95539), (391, 99609), (391, 99609)), ((97012, 2988), (91055, 8945), (91055, 8945), (85557, 14443), (85557, 14443), (77516, 22484), (22484, 77516), (14443, 85557), (14443, 85557), (8945, 91055), (8945, 91055), (2988, 97012))), 'B': (((99989, 11), (99989, 11), (99082, 918), (99008, 992), (918, 99082), (850, 99150), (10, 99990), (10, 99990)), ((99143, 857), (94188, 5812), (94188, 5812), (88479, 11521), (10747, 89253), (5398, 94602), (5398, 94602), (791, 99209))), 'C': (((99966, 34, 0), (97738, 2262, 0), (661, 99328, 11), (11, 99321, 668), (0, 2018, 97982), (0, 28, 99972)), ((99966, 34, 0), (97738, 2262, 0), (661, 99328, 11), (11, 99321, 668), (0, 2018, 97982), (0, 28, 99972))), 'D': (((98750, 1250, 0), (89272, 10728, 0), (82983, 17017, 0), (6237, 93219, 544), (3636, 92728, 3636), (544, 93219, 6237), (0, 17017, 82983), (0, 10728, 89272), (0, 1250, 98750)), ((98750, 1250, 0), (89272, 10728, 0), (82983, 17017, 0), (6237, 93219, 544), (3636, 92728, 3636), (544, 93219, 6237), (0, 17017, 82983), (0, 10728, 89272), (0, 1250, 98750)))}
    priors = {('A', 500, 8900): (7760921, 9784307, 8940201, 8837052, 8837052, 5840468, 5840468, 8837052, 8837052, 8940201, 9784307, 7760921), ('B', 500, 8900): (11919973, 13082209, 12870421, 10991588, 11244314, 13379121, 13592562, 12919811), ('C', 500, 8900): (12201620, 12438431, 24276499, 24447697, 13143555, 13492199), ('D', 500, 8900): (8171829, 10901477, 6425865, 13994789, 21012080, 13994789, 6425865, 10901477, 8171829), ('A', 680, 8900): (8059480, 9773324, 8959137, 8765264, 8765264, 5677531, 5677531, 8765264, 8765264, 8959137, 9773324, 8059480), ('B', 680, 8900): (12546647, 12536608, 12319029, 11376327, 11579481, 12849945, 13070051, 13721912), ('C', 680, 8900): (12084471, 12462819, 24261961, 24522288, 13183378, 13485083), ('D', 680, 8900): (7952246, 11273257, 6231781, 13636012, 21813407, 13636012, 6231781, 11273257, 7952246), ('A', 680, 9040): (8071310, 9786031, 8961441, 8760066, 8760066, 5661086, 5661086, 8760066, 8760066, 8961441, 9786031, 8071310), ('B', 680, 9040): (12559479, 12540512, 12317202, 11361135, 11564956, 12848168, 13073781, 13734768), ('C', 680, 9040): (12110448, 12476099, 24221808, 24481558, 13197442, 13512644), ('D', 680, 9040): (7981305, 11287007, 6226115, 13614525, 21782096, 13614525, 6226115, 11287007, 7981305), ('A', 745, 9040): (8180896, 9784344, 8971764, 8733795, 8733795, 5595407, 5595407, 8733795, 8733795, 8971764, 9784344, 8180896), ('B', 745, 9040): (12789083, 12334299, 12108796, 11515456, 11700088, 12646513, 12874665, 14031100), ('C', 745, 9040): (12068283, 12484877, 24216513, 24508447, 13211840, 13510040), ('D', 745, 9040): (7901852, 11421824, 6155674, 13484248, 22072805, 13484248, 6155674, 11421824, 7901852), ('A', 745, 9300): (8203751, 9808661, 8977055, 8724034, 8724034, 5562464, 5562464, 8724034, 8724034, 8977055, 9808661, 8203752), ('B', 745, 9300): (12815080, 12341734, 12105797, 11484289, 11670380, 12643649, 12881828, 14057244), ('C', 745, 9300): (12116507, 12509565, 24141954, 24432717, 13237947, 13561310), ('D', 745, 9300): (7955642, 11447643, 6145288, 13444529, 22013796, 13444529, 6145288, 11447643, 7955642), ('A', 1000, 9300): (8642471, 9432566, 9432566, 8619213, 8619213, 5253972, 5253972, 8619213, 8619213, 9432566, 9432566, 8642471), ('B', 1000, 9300): (13731973, 11357967, 11357967, 12179834, 12283630, 11917473, 11917473, 15253683), ('C', 1000, 9300): (11951670, 12543947, 24120996, 24537890, 13294574, 13550924), ('D', 1000, 9300): (7642878, 11979148, 5867607, 12930741, 23159251, 12930741, 5867607, 11979148, 7642878), ('A', 500, 0): (7141231, 9079259, 8857392, 9130882, 9130882, 6660354, 6660354, 9130882, 9130882, 8857392, 9079259, 7141231), ('B', 500, 0): (11337375, 12851210, 13001621, 11674323, 11903677, 13511723, 13377349, 12342721), ('C', 500, 0): (10610066, 11565526, 26802157, 27000936, 12215995, 11805321), ('D', 500, 0): (6496740, 10057738, 6784030, 15280531, 22761922, 15280531, 6784030, 10057738, 6496740), ('A', 1000, 10000): (8712959, 9484229, 9484229, 8591785, 8591785, 5135013, 5135013, 8591785, 8591785, 9484229, 9484229, 8712959), ('B', 1000, 10000): (13825953, 11368211, 11368211, 12060908, 12171333, 11928000, 11928000, 15349384), ('C', 1000, 10000): (12080933, 12610891, 23920488, 24333190, 13364967, 13689530), ('D', 1000, 10000): (7784577, 12051699, 5841182, 12826403, 22992278, 12826403, 5841182, 12051699, 7784577)}
    return SimpleNamespace(**locals())

p09_data_tools = p09_data_section()

def p09_cover_rate_section():
    Q = p07_split_rate_tools.Q
    lru_cache = p07_split_rate_tools.lru_cache
    comb = p07_split_rate_tools.comb
    Counter = p07_split_rate_tools.Counter
    T = p07_split_rate_tools.T
    S = p07_split_rate_tools.S
    product = p07_split_rate_tools.product
    tables = p07_split_rate_tools.tables
    upper = p07_split_rate_tools.upper
    log_lower = p07_split_rate_tools.log_lower
    D0 = p07_split_rate_tools.D0
    KOLD = p07_split_rate_tools.KOLD
    nu = p07_split_rate_tools.nu
    omega = p07_split_rate_tools.omega
    ALPHA = p07_split_rate_tools.ALPHA
    RELAX = p07_split_rate_tools.RELAX
    mc = p07_split_rate_tools.mc
    child = p07_split_rate_tools.child
    observation = p07_split_rate_tools.observation
    paired = p07_split_rate_tools.paired
    prev = p07_split_rate_tools.prev
    channels = p09_data_tools.channels
    priors = p09_data_tools.priors
    XI = Q('.904')
    INTERVALS = ((Q('.50'), Q('.68'), Q('.89')), (Q('.68'), Q('.745'), XI), (Q('.745'), Q('1'), Q('.93')))
    SHAPES = {'A': (3, 0), 'B': (2, 1), 'C': (1, 1), 'D': (2, 0)}

    def hi(x):
        return -log_lower(1 / Q(x))

    def binary(p):
        return p * hi(1 / p) + (1 - p) * hi(1 / (1 - p))

    def exps(xi):
        return (-D0 * xi + KOLD * (1 - xi), omega * (1 - xi) - nu * xi, nu * xi + (1 - omega) * (1 - xi))

    @lru_cache(None)
    def shape(name):
        i, v = SHAPES[name]
        u = i - 1 + v
        m = 3 - u
        t = 1 - v
        rows = []
        for x, z, y in product(range(m + 1), range(t + 2), range(u)):
            D = x + z + y
            h = min((D - x, x), (i - D + x, 4 - i - x))
            g = (min(D, 4 - D),)
            W = []
            for d in (0, 1):
                A = tables(0, d)[0]
                W.append(A[0, i, h] * A[1, 1, g])
            rows.append((x, ((x + z, y), D), comb(m, x), tuple(W)))
        for d in (0, 1):
            T = channels[name][d]
            assert len(T) == len(rows)
            deterministic = {}
            for row, (x, q, _, _) in zip(T, rows):
                assert len(row) == m + 1 and min(row) >= 0 and (sum(row) == 100000)
                assert deterministic.setdefault((x, q[d]), row) == row
                if name in 'CD':
                    err = 1 - Q(row[x], 100000)
                    assert err <= (Q('.025') if name == 'C' else Q('.18'))
            for x in range(m + 1):
                terms = [row for row, letter in zip(T, rows) if letter[0] == x]
                assert hi(Q(sum(map(max, zip(*terms))), 100000)) < Q('.3')
        assert binary(Q('.025')) + Q('.025') < Q('.2')
        assert binary(Q('.18')) + Q('.18') < 1
        return (i, v, u, m, t + 1, tuple(rows))

    @lru_cache(None)
    def dual(name, l, xi):
        """Upper bound on weighted log cost per site before common source length."""
        g, h, r = exps(xi)
        i, v, u, m, L, rows = shape(name)
        prob = priors[name, 1000 * l, 10000 * xi]
        assert len(prob) == len(rows) and min(prob) > 0
        vals = [(1 + g) * hi(c) + r * ((1 - l) * hi(A[0]) + l * hi(A[1])) for x, q, c, A in rows]
        for d, fraction in ((0, 1 - l), (1, l)):
            if not fraction:
                continue
            marg = Counter()
            X = Counter()
            P = Counter()
            for mass, row, (x, q, c, A) in zip(prob, channels[name][d], rows):
                for a, t in enumerate(row):
                    marg[a] += mass * t
                    X[a, x] += mass * t
                    P[a, q[d]] += mass * t
            total = sum(marg.values())
            assert total == 100000 * sum(prob)
            for z, (row, (x, q, c, A)) in enumerate(zip(channels[name][d], rows)):
                for a, w in enumerate(row):
                    if w == 0:
                        continue
                    t = Q(w, 100000)
                    assert min(X[a, x], P[a, q[d]]) > 0
                    vals[z] += fraction * t * (hi(t * total / marg[a]) + (1 + g) * hi(Q(marg[a], X[a, x])) + r * hi(Q(marg[a], P[a, q[d]])))
        return max(vals)

    @lru_cache(None)
    def atom(name, l, xi):
        g, h, r = exps(xi)
        i, v, u, m, L, rows = shape(name)
        mask = Q(comb(3, i - 1 + v), comb(4, i))
        return mask * Q(1, 2 ** v) * Q(2 ** v, 2 ** (4 - u)) * upper(L, 1 + h) * upper(2, dual(name, l, xi))

    @lru_cache(None)
    def matrix(o, l, xi):
        g, h, r = exps(xi)
        E, R = (tables(o, x)[0] for x in (0, 1))

        def blend(i, j, H):
            return sum((upper(t * E[0, i, a] * E[1, j, b], 1 - l) * upper(R[0, i, a] * R[1, j, b], l) for t, a, b in H))
        T = {}
        for i, j in product(S, repeat=2):
            T[i, j] = sum((pr * upper(c, g) * upper(L, h) * upper(blend(i, j, H), r) / 2 ** v for (v, c, L, H), pr in paired(o, i, j).items() if o or j != 1 or (i, v) not in SHAPES.values()))
        if o == 0:
            for name, (i, v) in SHAPES.items():
                T[i, 1] += atom(name, l, xi)
        return T

    def value(ns, o, l, xi):
        n = dict(zip(S, ns))
        _, Y0, M0 = tables(o, 0)
        _, Y1, M1 = tables(o, 1)
        Y = {i: (1 - l) * Y0[i] + l * Y1[i] for i in S}
        mean = sum((n[i] * ((1 - l) * M0[side, i] + l * M1[side, i]) for side, i in product((0, 1), S)))
        M = matrix(o, l, xi)
        r = xi * nu + (1 - xi) * (1 - omega)
        return r * mean + sum((n[i] * log_lower(sum(ns) * Y[i] / sum((M[i, j] * Y[j] * n[j] for j in S))) for i in S))

    @lru_cache(None)
    def profiles(spec, frac, alpha):
        p, d, L, s, kap, phi, lam, n2, ms, eps, b, ell = map(Q, spec[:12])
        frac = Q(frac)
        alpha = Q(alpha)
        f = 1 - p - L
        R = f + d
        V = 2 * f + d - s
        N = V / 4
        n3 = (f - N - n2) / 2
        ns = (N - n2 - n3, n2, n3)
        assert prev.validate(spec, frac, alpha) > 0
        n1u = (1 - frac) * ns[0]
        threshold = Q('.03')
        assert s - ell > n2 + Q('.2') * threshold
        assert d > (n1u - threshold) * hi(3) + Q('1.2') * threshold
        assert p - ms > D0 * R + b + Q('.3') * n1u
        beta = {}
        cursor = RELAX
        for left, right, xi in (*INTERVALS, (RELAX, RELAX, Q(0)), (Q(1), Q(1), Q(1))):
            if 0 < xi < 1:
                assert cursor == left and right > left
                cursor = right
            vals = []
            for l in (left, right):
                tilt = (1 - frac) * value(ns, 0, l, xi) + frac * value(ns, 1, l, xi)
                vals.append(tilt - D0 * R * xi + (KOLD * R - l * (d - s)) * (1 - xi))
            print('P09 interval, xi, endpoints', float(left), float(right), float(xi), *(float(z) for z in vals))
            beta[xi] = min(vals)
        assert cursor == 1 and len(beta) == len(INTERVALS) + 2
        return beta

    def prices(spec, frac, alpha, a, chi):
        P, d, L, s, kap, phi, lam, n2, ms, eps, b, ell = map(Q, spec[:12])
        a = Q(a)
        C = 1 - Q(3, 2) * a
        alpha = Q(alpha)
        assert Q(0) <= a <= Q('.01') and P - ms < chi
        fees = {'floor and zero support': 2 + a - D0 + C * (eps - b), 'long': 2 + a + C * (eps - b + max(alpha * (b - chi), b - chi))}
        for xi, beta in profiles(spec, frac, alpha).items():
            fees['profile ' + str(xi)] = 2 + a - D0 * xi + (1 - xi) * (KOLD - C * P) + C * (eps - b + max(Q(0), alpha * (b - beta)))
        return fees

    def validate(spec, frac, alpha):
        """Only the local MC10 hypotheses. The comparison with price uses prices()."""
        return min(profiles(spec, frac, alpha).values())
    return SimpleNamespace(**locals())

p09_cover_rate_tools = p09_cover_rate_section()

def g06_transfer_section():
    from fractions import Fraction as Q

    def stage(a, h, t, u, spec):
        p0, k0, l0, ms0, d0, s0, lam0, phi0, c0, e0, b0 = spec
        C = 1 - (1 + t) * a
        r = (t + u) * a
        assert 0 <= r <= a and C > 0
        p, k, l, ms, d, s, lam, ph, e, j = [C * x for x in (p0, k0, l0, ms0, d0, s0, lam0, phi0, e0, b0)]
        k -= u * a
        l += t * a
        w = 1 - a - p
        low = p - d + a
        f = w - l
        v = 2 * f + d - s
        mf = p - ms - s
        uf = v - mf
        b = l - k + e - r
        q = mf + s - j
        g = uf + b + q
        extra = j - e
        assert min(w - p, s, d - s, p - d, k - e, k - s, b, low, f - lam, mf, uf - f - d, lam) > 0
        assert w + d + low == 1
        assert C * (1 - p0 - l0) == f
        assert b == C * (l0 - k0 + e0)
        assert C * (k0 - e0) - u * a == k - e
        dense = g + ph + l + a + extra + low + p
        assert dense == 2 - C * (k0 - phi0) - t * a
        assert 2 + k - p == 2 - C * (p0 - k0) - u * a
        prices = {'dense': dense, 'full transforms': dense - ph, 'left': l + f + d + low + p + a + extra, 'right': l + f + d + low + p + a + extra + b + q, 'ordinary and phase': 2 + k - p, 'dictionaries': 1 + a + k + s + Q('.585') * l + c0 * v, 'right writes': 1 + a + l + q + extra, 'high coverage': 2 * w + d + a, 'frame choices': k + 2 * s + a, 'all reads': 1 + w + a + r, 'list and reconstruction': 1 + w + a, 'initial projection': 1 + a + p, 'weighted collisions': 2 - p, 'heavy products': 1 - a + h + p, 'heavy reads': 1 + 2 * a, 'small scans': 1 + a, 'original tests': 1 + h, 'prefix filters': 1 + 2 * p}
        assert min(j - e, e, s - j) > 0
        prices['ordinary kernel hits'] = 2 + a + e - p
        return prices

    def geometry_fee(ic, spec, chi, a, t, u, k, problem):
        adaptive = ic.adaptive
        mc = adaptive.mc
        uniform = mc.uniform
        rd = mc.rd
        old = mc.old
        P = Q(spec[0]) if spec else old.p0
        C = 1 - (1 + t) * a
        q = C * P
        if spec:
            d, s, eps, b = map(Q, [spec[1], spec[3], spec[9], spec[10]])
            L = Q(spec[2])
            f = 1 - P - L
            R = f + d
            assert t == u == Q(1, 2)
            assert C * (L + eps - Q(spec[4])) > 0 and k > 0
            assert ic.KOLD * (f + s) > b
            for alpha in (Q(0), ic.ALPHA):
                assert (1 - ic.D0) * (1 - C * R * alpha) > C * (P - ic.RELAX * alpha * (d - s))
            prices = stage(a, k, t, u, rd.change(spec))
            assert prices['ordinary kernel hits'] == 2 + a + C * (eps - P)
            assert ic.D0 == adaptive.D0 and ic.KOLD == adaptive.KOLD and (ic.RELAX == adaptive.RELAX)
            prices.update(adaptive.prices(spec, ic.FRAC, ic.ALPHA, a, chi))
        else:
            prices = rd.endpoint(a, k, t, u, None, Q(0))
        if problem == 'conv':
            assert uniform.end <= q <= uniform.ceilq and a <= uniform.small
            for name in ('heavy products', 'heavy reads', 'small scans', 'original tests', 'prefix filters'):
                del prices[name]
        else:
            assert problem == '3SUM'
            assert prices['heavy products'] == 1 - a + k + q
            assert prices['heavy reads'] == 1 + 2 * a
            assert prices['small scans'] == 1 + a and prices['original tests'] == 1 + k
        return prices
    return SimpleNamespace(**locals())

g06_transfer_tools = g06_transfer_section()

def g07_verify_section():
    lru_cache = local_run_tools.lru_cache
    Q = local_run_tools.Q
    lcm = local_run_tools.lcm
    poly = local_run_tools.poly
    ORIGIN = local_run_tools.ORIGIN
    PAIRS = local_run_tools.PAIRS
    descend = local_run_tools.descend
    D = local_run_tools.D
    arr = local_run_tools.arr
    val = local_run_tools.val
    params = local_run_tools.params
    engine = local_run_tools.engine
    args_for = local_run_tools.args_for
    packed = local_run_tools.packed
    solve = local_run_tools.solve
    parallel_fallback = full_verify_tools.mus0
    from multiprocessing import get_context
    from hashlib import sha256
    from time import monotonic
    import os, json
    MOVE = Q('.009')
    LEVEL = Q(1)
    BOUND = Q(1000)
    INWARD = (('1.90', '.110', '.200'), ('1.95', '.105', '.200'))
    OUTWARD = (('1.85', '.110', '.200'), ('1.75', '.115', '.190'))

    @lru_cache(None)
    def controls(v0, v1, t0, t1, options, depth):
        cap, positive, negative = options
        assert 0 <= depth <= 24 and 0 <= v0 <= v1 <= MOVE and (t0 <= t1)
        return arr((val(v0), val(v1), val(LEVEL), val(cap), val(t0), val(t1), depth, val(positive), val(negative)))

    def local(box, level):
        old = engine('full')
        for row in parallel_fallback:
            v = old(box, params(row))
            if v > D:
                return (v, 0)
        fn = engine('continued')

        def prove(v0, v1, t0, t1, rows):
            for option in rows if level >= 20 else rows[:1]:
                ans = fn(box, controls(v0, v1, t0, t1, option, level))
                if ans > D:
                    return ans
            return 0
        first = prove(0, 0, -BOUND, LEVEL, INWARD)
        if first <= D:
            return (0, -1)
        last = prove(MOVE, MOVE, LEVEL, BOUND, OUTWARD)
        if last <= D:
            return (0, -1)
        mid = prove(0, MOVE, LEVEL, LEVEL, OUTWARD)
        if mid <= D and level >= 20:
            mid = min(prove(0, MOVE / 2, LEVEL, LEVEL, OUTWARD), prove(MOVE / 2, MOVE, LEVEL, LEVEL, OUTWARD))
        return (min(first, last, mid), 1)

    def visit(item):
        nodes, b, w, tau, P, depth, mn, frontier = item
        leaves = closed = dep = 0
        best = 10 ** 6 * D
        details = [0, 0]
        rest = []
        todo = list(nodes)
        while todo:
            points, v, q, h = todo.pop()
            dep = max(dep, h)
            if min(v) >= 0:
                closed += 1
                continue
            if h == frontier:
                rest.append((points, v, q, h))
                continue
            if h >= mn and min(q) > 0:
                r = max((Q(-x, y) for x, y in zip(v, q) if x < 0))
                tri = tuple((tuple((Q(t, 2 ** h) for t in x)) for x in points))
                try:
                    box = args_for(tri, tau, b, w, P, r)
                except AssertionError:
                    box = None
                if box is not None:
                    data = packed(box)
                    level = 7 if h < 17 else 13 if h < 21 else 16 if h < 24 else 20
                    ans, kind = local(data, level)
                    if ans > D:
                        assert 0 <= kind <= 1
                        best = min(ans, best)
                        leaves += 1
                        details[kind] += 1
                        continue
            if h == depth:
                raise AssertionError(('unresolved triangle', h, points))
            i, j = max(PAIRS, key=lambda p: sum(((x - y) ** 2 for x, y in zip(points[p[0]], points[p[1]]))))
            for a, c in ((i, j), (j, i)):
                child, y = descend(points, v, a, c)
                _, z = descend(points, q, a, c)
                todo.append((child, y, z, h + 1))
        return (closed, leaves, dep, best, details, rest)

    def stamp(obj):
        return sha256(json.dumps(obj, separators=(',', ':')).encode('ascii')).hexdigest()

    def frontier(b, w, tau, P, depth, mn):
        H = lcm(*(u.denominator for u in (*b, *w, P)))
        b1 = [int(z * H) for z in b]
        w1 = [int(z * H) for z in w]
        g = int((P - w[1]) * H)
        v = poly(b1, w1, tau, g)
        v2 = poly(b1, w1, tau, g + H)
        q = tuple((y - x for x, y in zip(v, v2)))
        assert min(q) >= 0 and max(q) > 0 and (depth > 16)
        common = (b, w, tau, P, depth, mn)
        a, l, d, m, counts, tasks = visit(([(ORIGIN, v, q, 0)], *common, 16))
        signature = (H, b1, w1, tau, g, depth, mn)
        assert all((h == 16 for _, _, _, h in tasks))
        assert len({tuple((tuple(x) for x in pts)) for pts, _, _, _ in tasks}) == len(tasks)
        hashes = [stamp((signature, pts, h, list(y), list(z))) for pts, y, z, h in tasks]
        doc = {'signature': signature, 'ordinary': a, 'angle': l, 'd': d, 'min': m, 'details': list(counts), 'hashes': hashes}
        return (common, (a, l, d, m, counts), tasks, doc)

    def worker(entry):
        number, task, common = entry
        return (number, task, visit(([task], *common, None)))

    def solve(b, w, tau, P, depth=31, mn=12, pr=True, step=40):
        t0 = monotonic()
        common, (a, l, d, m, counts), tasks, doc = frontier(b, w, tau, P, depth, mn)
        root = stamp(doc)
        njobs = int(os.environ.get('PARALLEL', '3'))
        assert 1 <= njobs <= 12
        engine('full')
        engine('continued')
        print('frontier', len(tasks), 'workers', njobs, 'initial', a, l, d, counts, 'manifest', root, 'seconds', round(monotonic() - t0, 2), flush=True)
        seen = {}
        with get_context('fork').Pool(njobs) as pool:
            for j, task, record in pool.imap_unordered(verify_subtree, ((j, x, common) for j, x in enumerate(tasks))):
                assert 0 <= j < len(tasks) and j not in seen and (task == tasks[j])
                closed, leaves, dep, best, details, rest = record
                assert not rest and leaves + closed > 0 and (sum(details) == leaves)
                seen[j] = record[:-1]
                a += closed
                l += leaves
                d = max(d, dep)
                m = min(m, best)
                counts = [x + y for x, y in zip(counts, details)]
                if step and len(seen) % step == 0:
                    print('frontier done', len(seen), 'of', len(tasks), 'progress', l, a, d, m / D, counts, 'seconds', round(monotonic() - t0, 2), flush=True)
        assert set(seen) == set(range(len(tasks))) and sum(counts) == l
        results = stamp([seen[j] for j in range(len(tasks))])
        if pr:
            print('closed, angle certificates, depth, min ratio', a, l, d, m / D, 'Three chords and continuous centers', counts, 'results', results, 'seconds', round(monotonic() - t0, 2))
        return (a, l, d, m)
    return SimpleNamespace(**locals())

g07_verify_tools = g07_verify_section()

def tangent_verify_section():
    solve = local_run_tools.solve
    POS = ((0, '.28', '.020'), ('.28', '.49', '.047'), ('.49', '.67', '.066'), ('.67', '.85', '.086'), ('.85', 1, '.090'))
    NEG = ((0, '.15', '-.009'), ('.15', '.31', '.023'), ('.31', '.50', '.048'), ('.50', '.75', '.069'), ('.75', 1, '.082'))
    mus0 = (('1.66', '.123', '.193', POS, NEG),)
    exact_solve = local_run_tools.solve

    def solve(b, w, tau, P, depth=30, mus=mus0, mn=12, pr=True, step=0):
        return exact_solve(b, w, tau, P, depth, mus, mn, pr, 'tangent', step)
    return SimpleNamespace(**locals())

tangent_verify_tools = tangent_verify_section()

def m04_residual_rate_section():
    from fractions import Fraction as Q
    from math import comb
    log_lower = kernel_rate_tools.log_lower
    moments = kernel_rate_tools.moments
    many = multi_chart_rate_tools

    def cross(ns, q, ys, G):
        N = sum(ns)
        Y = dict(zip(range(1, 4), map(Q, ys)))

        def theta(i, j):
            return sum((Q(comb(i, h) * comb(4 - i, j - h), comb(4, j)) * q ** (j - h) * G[4 - i - j + h] for h in range(max(0, i + j - 4), min(i, j) + 1)))
        return sum((ns[i - 1] * log_lower(Y[i] * N / sum((theta(i, j) * Y[j] * ns[j - 1] for j in Y))) for i in Y))
    return SimpleNamespace(**locals())

m04_residual_rate_tools = m04_residual_rate_section()

def g07_rate_section():
    from fractions import Fraction as Q
    adaptive = p09_cover_rate_tools
    line = g07_verify_tools
    g03 = tangent_verify_tools
    old = m04_residual_rate_tools
    from functools import lru_cache
    spec = ('0.33985514', '0.29476219', '0.10575186', '0.06988484', '0.17385181', '0.00784924', '0.42500626', '0.02070912', '0.04389091', '0.06810000', '0.06924000', '.0383', (66337198, 116163838, 100000000), ('1.00000000', '1.48795179', '2.21874154'), ())
    bridge = ('0.33978414', '0.29432413', '0.10672414', '0.06977082', '0.17382409', '0.00786479', '0.42432164', '0.02067710', '0.04429444', '0.06710000', '0.06902000', '.0383', (66338617, 116166463, 100000000), ('1.00000000', '1.48796335', '2.21877826'), ())
    bridge2 = ('0.33963411', '0.29339526', '0.10876513', '0.06953173', '0.17381508', '0.00799680', '0.42288223', '0.02059322', '0.04514153', '0.06505000', '0.06859000', '.0383', (66341179, 116169674, 100000000), ('1.00000000', '1.48798608', '2.21884505'), ())
    bridge3 = ('0.33921876', '0.29078116', '0.11420505', '0.06889779', '0.17375500', '0.00829200', '0.41903880', '0.02040420', '0.04739930', '0.05955000', '0.06788000', '.0383', (66340310, 116170782, 100000000), ('1.00000000', '1.48800297', '2.21889745'), ())
    FRAC = Q('.111')
    ALPHA = adaptive.ALPHA
    RELAX = Q('.50')
    KOLD = adaptive.KOLD
    D0 = adaptive.D0

    def stronger(b, w, tau, excess, **kwargs):
        closed, count, dep, best = line.solve(b, w, tau, w[1] + excess)
        assert count > 0 and best > line.D
        return (closed + count, dep)

    def tangent(b, w, tau, excess, **kwargs):
        closed, count, dep, best = g03.solve(b, w, tau, w[1] + excess)
        assert count > 0 and best > line.D
        return (closed + count, dep)

    def core(spec, check):
        log_lower = m04_residual_rate_tools.log_lower
        cross = m04_residual_rate_tools.cross
        many = m04_residual_rate_tools.many
        comb = m04_residual_rate_tools.comb
        P, D, L, S, K, PHI, LAM, N2, MS, EPS, B, ELL = map(Q, spec[:-3])
        TAU, Y0, Y1 = spec[-3:]
        DELTA = K - PHI
        LIMIT = 2 - DELTA
        W = 1 - P
        F = W - L
        R = F + D
        V = 2 * F + D - S
        MF = P - MS - S
        N = V / 4
        N3 = (F - N - N2) / 2
        N1 = N - N2 - N3
        ns = (N1, N2, N3)
        QSTAR = MF + S - B
        assert N < F - ELL
        UF = V - MF
        B0 = L + EPS - K
        G = UF + B0 + QSTAR
        assert min(*ns, MF, S - B, B - EPS, B0, K - EPS, F - LAM - ELL, ELL, UF - F - D, P - D, D - S) > 0
        assert sum(ns) == N and sum((i * r for i, r in enumerate(ns, 1))) == F
        assert 2 * max(TAU) < sum(TAU)
        chi = cross(ns, Q(1, 2), Y0, [Q(1)] * 4)

        def H(i):
            return sum((Q(comb(i, j), 2 ** i) * log_lower(Q(2 ** i, comb(i, j))) for j in range(i + 1)))
        Hfull, extra, HV = adaptive.observation(ns, FRAC)
        margins = {'joint': Hfull + extra - F, 'bit': HV - ELL, 'centered': L * log_lower(Q(4, 3)) - MS, 'psi': N * log_lower(Q(8, 5)) - MF, 'chi': chi - MF - S, 'free': N * log_lower(Q(16, 7)) - MF, 'source': sum((ns[i - 1] * H(i) for i in range(1, 4))) - LAM, 'row': sum((ns[i - 1] * H(4 - i) for i in range(1, 4))) - F + ELL}
        print('mF', MF, 'q', QSTAR, 'F+d', R, 'V', V, 'B0', B0)
        print('n_i', *(float(x) for x in ns))
        print('chi', float(chi))
        for k, v in margins.items():
            print('margin', k, float(v))
        assert min(margins.values()) > Q('.00000001')
        assert min(margins['source'], margins['row'], margins['bit'], margins['joint']) > Q('.0000001')
        b = (B0 + QSTAR / 2, D / 2, LAM / 2)
        w = (F + D / 2 - LAM / 2, UF + QSTAR / 2 - LAM / 2, F + D / 2 + QSTAR / 2)
        assert G + L + 2 * P - D + B - EPS == 2 - K
        assert b[2] + w[0] + b[1] == w[2] + b[1] - QSTAR / 2 == F + D < UF == w[1] + b[2] - QSTAR / 2
        print('b', b, 'w', w, 'tau', TAU)
        leaves, depth = check(b, w, TAU, G + PHI - w[1], depth=42, pr=True)
        print('total leaves,depth', leaves, depth)
        assert KOLD * (F + S) > B
        assert (1 - D0) * (1 - R * ALPHA) > P - RELAX * ALPHA * (D - S)
        assert 1 - D0 > P
        assert P - K > DELTA
        return chi

    @lru_cache(None)
    def geometry(row=spec):
        adaptive = p09_cover_rate_tools
        check = stronger if row != bridge3 else tangent
        chi = core(row, check)
        assert adaptive.validate(row, FRAC, ALPHA) > 0
        return chi
    return SimpleNamespace(**locals())

g07_rate_tools = g07_rate_section()

def m01_rate_section():
    from fractions import Fraction as Q

    def P(*args):
        a, b, c = sorted(args, reverse=True)
        return a + b + max(0, (a + b) * c - a * b) ** 2 / (4 * a * b * c)

    def report(r):
        r = Q(r)
        u = C = 1 - r / 2
        y = 3 * r
        A = 3 * r / 2
        L = 2 * r
        T = u + r
        assert 0 < r and r < y < u < 1 and (4 * r <= u) and (y + r < 1)
        assert L == 1 - u + A and A - r == 1 - C and (L + C == 2 - u + r)
        assert 2 - u - C == r and 2 - C == T and (T + C == 2)
        assert T - r == C and L <= C / 2
        prices = {'pilot': P(Q(1), 4 * r, 3 * r), 'product': P(T - r, L, C), 'sort survivors': 2 - u + y, 'covers': 2 - u + y - r, 'strict comparisons': 2 - r, 'lists': u + max(L, C), 'left': T + L, 'right': L + C, 'actual degrees': u + C, 'pilot differences': 1 + y}
        assert prices['pilot'] == 1 + 4 * r + max(0, 12 * r - 1) ** 2 / Q(48)
        for eta in (Q(0), r):
            assert 2 * (r - eta) <= T - eta
            assert P(T - eta - (r - eta), L, C) == prices['product']
            assert u + C - eta + eta == 2 - r
            assert T - eta + eta + L <= 2 - r
            assert T - eta <= T and 2 * r <= T
        assert max(prices.values()) == 2 - r
        print('r', float(r), 'axes', tuple((float(x) for x in (T - r, L, C))), 'pilot', float(prices['pilot']), 'maximum', float(max(prices.values())))
        return prices
    return SimpleNamespace(**locals())

m01_rate_tools = m01_rate_section()

def gram_rate_section():
    from fractions import Fraction as Q

    def price(*rates):
        a, b, c = sorted(rates, reverse=True)
        return a + b + max(Q(0), (a + b) * c - a * b) ** 2 / (4 * a * b * c)
    return SimpleNamespace(**locals())

gram_rate_tools = gram_rate_section()

def c9_supply_rate_section():
    from fractions import Fraction as F
    from math import ceil
    d = F('.1594002')
    low = F('.11')
    p = F('.3243404')

    def first_rates(delta):
        assert low <= delta <= d and d < F('.16017')
        h = (1 + p) / 2
        k = 1 - p
        x = delta
        rho = 1 + p + F('.001')
        J1 = 128
        assert 0 < x < h / 2 and k == 2 - 2 * h and (rho > 2 - k)
        stages = {'first pairs': 2 * h + x, 'survey and real covers': 1 + h + x, 'Gram and low coefficients': 2 * h + 2 * x, 'vector arithmetic': h + 4 * x, 'inverse': 2 * h + 2 * x + (h - 2 * x) ** 2 / (4 * (h - x)), 'long codes': 1 + 3 * x, 'individual filter': rho + 2 * x + 2 * rho / J1, 'full scans': 1 + 3 * x + 2 * rho / J1, 'prime menus': 3 * x + 4 * rho / J1, 'charts': F('1.8405998'), 'target projection': 1 + p + x, 'collisions and returned pairs': 2 - p + x, 'chart copies': 1 + x, 'all original verifications': 2 - p}
        assert max(stages.values()) <= 2 - d
        return stages

    def two_layer_rates(delta, zeta=F('.0005')):
        assert low <= delta <= d and 0 <= zeta <= F('.001')
        first = first_rates(delta)
        alpha = delta / 2 - zeta
        r = 2 * alpha
        x = F(1, 2) - delta - zeta
        h = F(1, 2) + delta - zeta
        h0 = (1 + delta) / 2
        k = 1 - delta
        rho = 1 + delta + zeta / 4
        assert k / 2 - alpha > 2 * alpha and alpha > 0
        assert 0 < delta < x < 1 - 2 * delta
        assert h0 < 2 * x and h0 > x
        assert rho >= 2 - k and 2 * h - rho == r - zeta / 4
        assert 1 + h - r + x == 2 - delta
        assert 2 * h0 + 2 * x == 2 - delta - 2 * zeta
        m1 = F('1.2') * zeta
        m2 = F('.16') * zeta
        if zeta:
            J = ceil(2 / zeta) + 96
            assert rho > 2 - k
            assert 2 * rho / J <= m1 and 2 * r / J <= m2
        result = {'first stage': max(first.values()), 'sparse incident surveys': 1 + h - r + x, 'representation checks': 1 + r + x, 'Gram, inverse, first full sums': 2 * h0 + 2 * x, 'scalar and vector arithmetic': h0 + 3 * x, 'final long labels and source copies': 1 + 2 * x, 'second short sum tables': 2 * h + x, 'full representative checks': 1 + r + 2 * x, 'rounded count trials': rho + 2 * x + m1, 'remainder trees and labels': 1 + 2 * x + m1, 'prime multiplier lists': 3 * x + 2 * m1, 'incidence menu residues': 1 + 2 * x + m2, 'incidence menu collision tests': 1 + r + 2 * x + m2, 'incidence prime multiplier lists': 3 * x + 2 * m2, 'offset selection': 1 + x + 2 * r, 'marked direct reporting': 2 - delta, 'initial report reads': 1 + x + delta, 'all class expansions and verifications': 1 + k}
        assert max(result.values()) == 2 - delta
        return (h0, k, x, rho, result)
    return SimpleNamespace(**locals())

c9_supply_rate_tools = c9_supply_rate_section()

def arbitrary_endpoint_rate_section():
    from fractions import Fraction as Q
    price = gram_rate_tools.price
    two_layer_rates = c9_supply_rate_tools.two_layer_rates

    def check(name, params, method, strict, h=None):
        d, x = map(Q, params)
        print('\n', name, 'delta', float(d), 'x', float(x))
        nominal = 2 - d
        assert 0 < d < x <= Q(1, 2) or d == x == Q('.16017')
        rows = {'staircase and requests': 2 - d, 'scalar prefix': price(1 - x, 1, 2 * d), 'first incidences': 1 + d}
        if method != 'LV':
            rows.update({'second incidences': 1 + 2 * d, 'third incidences': 1 + 3 * d, 'order-one scalar': price(1 - x, 1, 4 * d)})
        if method == 'full':
            rows['order-two exact'] = price(1 - x, 1, 6 * d)
        if method in ('split', 'approx', 'adaptive'):
            assert 2 * x < 1 - d
            h = Q(h)
            print('h', float(h))
            assert 0 < h < min(x, 2 * d)
            t = 6 * d - (3 if method == 'adaptive' else 2) * h
            width = 4 * d + (h if method == 'split' else -h / 2 if method == 'adaptive' else 0)
            if method == 'adaptive':
                b = 1 - x
                c = 4 * d
                assert b >= Q('.65') and b + h < 1
                assert c - h / 2 > Q(1, 2) and c <= Q('.69')
                assert 1 - c / (4 * b * b) > (Q(1, 2) + 1 / (4 * b)) / 2
            assert t > 0 and width > 0
            rows.update({'order-two approximate': price(1 - x, 1, t), 'small exact counts': price(1 - x + h, 1, 2 * d + h), 'small rank buckets': price(1 - x + h, 1, width), 'expanded left records': 1 + 2 * d + h, 'whole slot-register reads': 2 * x})
        if name == 'Main deterministic':
            _, _, sx, _, srows = two_layer_rates(d)
            assert sx == x
            rows['two-layer supply'] = max(srows.values())
            assert rows['order-two approximate'] < Q('1.830087')
            assert rows['small rank buckets'] < Q('1.831483')
            assert rows['small exact counts'] < Q('1.765')
            assert rows['order-one scalar'] < Q('1.755')
        for key, val in rows.items():
            print(f'{key:34s} {float(val):.12f} margin {float(nominal - val):.12f}')
            assert val <= nominal, (key, val, nominal)
        assert nominal < Q(strict)
        print('Nominal', float(nominal), 'strict', strict, 'allowance', float(Q(strict) - nominal))
    return SimpleNamespace(**locals())

arbitrary_endpoint_rate_tools = arbitrary_endpoint_rate_section()

import sys
from fractions import Fraction as Q
g = g07_rate_tools
geometry_fee = g06_transfer_tools.geometry_fee
m = mc04_restarted_rate_tools
report = m01_rate_tools.report
check = arbitrary_endpoint_rate_tools.check
ordinary = four_site_rate_tools.check
D = Q(1, 6)
sigma = Q('1.83399743')

def formation(y, k):
    eta = Q(1, 12)
    s = 2 * eta
    h = 1 - k / 2
    H = h + eta
    rho = 2 - k + Q('.001')
    J = 1024
    assert k / 2 > 3 * eta and h > y and (2 * H - rho == s - Q('.001'))
    costs = [1 + H - s + y, 1 + s + y, 2 * h + 2 * y, h + 3 * y, 1 + 2 * y, 2 * H + y, 1 + s + 2 * y, 2 * h + 2 * y + max(0, h - 2 * y) ** 2 / (4 * (h - y)), rho + 2 * y + 2 * rho / J, 1 + 2 * y + 2 * rho / J, 3 * y + 4 * rho / J, 1 + 2 * y + 2 * s / J, 1 + s + 2 * y + 2 * s / J, 3 * y + 4 * s / J, 1 + y + 2 * s, 1 + k]
    assert max(costs) <= 2 - D
    print('3SUM cutoff', y, 'formation at most', max(costs))

def reductions():
    formation(D, Q('.64'))
    x = Q('.33')
    formation(x, 1 - D)
    assert x > Q('.32927') and D < x and (1 + x + D <= 2 - D)
    assert Q('.36') + Q('.64') == 1
    check('Endpoint search', ('.17023', '.32927'), 'adaptive', '1.833333', '.09476')
    report(D)
    ordinary()
    m.audit()

def listing(full):
    g.old.moments()
    assert m.small == Q('.01') and m.D == D
    if full:
        assert g.adaptive.child.run()
    ends = list(map(Q, ['0', '.000176', '.00081', '.00217', '.00595', '.01']))
    sheets = (g.spec, g.bridge, g.bridge2, g.bridge3, None)
    peak = 0
    for v, a, b in zip(sheets, ends, ends[1:]):
        if v:
            chi = g.geometry(v) if full else g.core(v, lambda *args, **kwargs: ('omitted', 'omitted'))
            assert g.adaptive.validate(v, g.FRAC, g.ALPHA) > 0
        else:
            chi = Q(0)
        for u in (a, b):
            p = (1 - Q(3, 2) * u) * (Q(v[0]) if v else m.p0)
            assert m.top <= p <= m.ceilq
            costs = geometry_fee(g, v, chi, u, Q(1, 2), Q(1, 2), Q('.64'), 'conv')
            assert max(costs.values()) <= sigma
            peak = max(peak, *costs.values())
        print('Capped interval', a, b, 'verified', flush=True)
    assert peak == sigma and 2 - D < sigma < Q('1.8340')
    print('Exact nominal rate', peak)

KERNELS = {

'exact.hpp': r'''// Bounded integer arithmetic on an outward mesh. All sign and range tests
// are unconditional, including when NDEBUG is defined.
#pragma once
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <initializer_list>
#include <utility>
using Z=std::int64_t;
using W=__int128_t;
constexpr Z D=1000000000000000LL;
constexpr Z LIM=4000000000000000000LL;
struct Reject {};
inline void require(bool ok) { if (!ok) throw Reject(); }
inline Z narrow(W x) {require(-LIM<=x && x<=LIM); return (Z)x;}
// y>0 is a caller invariant.
inline W fl(W x,W y){return x<0 ? -(((-x)+y-1)/y) : x/y;}
inline W ce(W x,W y){return -fl(-x,y);}
struct I{
    Z lo,hi;
    I():lo(0),hi(0){}
    I(int n):lo(narrow(W(n)*D)),hi(lo){}
    static I box(W l,W h){require(l<=h); I r;r.lo=narrow(l);r.hi=narrow(h);return r;}
    static I at(W l){return box(l,l);}
    I l()const{return at(lo);}
    I h()const{return at(hi);}
};
inline I Q(Z a,Z b=1) {require(b>0);return I::box(fl(W(a)*D,b),ce(W(a)*D,b));}
inline I operator-(I x){return I::box(-x.hi,-x.lo);}
inline I operator+(I x,I y){return I::box(x.lo+y.lo,x.hi+y.hi);}
inline I operator-(I x,I y){return I::box(x.lo-y.hi,x.hi-y.lo);}
inline I operator*(I x,I y){
    W a=W(x.lo)*y.lo,b=W(x.hi)*y.lo,c=W(x.lo)*y.hi,d=W(x.hi)*y.hi;
    return I::box(fl(std::min({a,b,c,d}),D),ce(std::max({a,b,c,d}),D));
}
inline I operator/(I x,I y){
    require(y.lo>0);
    return I::box(fl(W(x.lo)*D,x.lo<0?y.lo:y.hi),ce(W(x.hi)*D,x.hi<0?y.hi:y.lo));
}
inline I sq(I x){
    W a=W(x.lo)*x.lo,b=W(x.hi)*x.hi;
    return I::box(x.lo<=0&&x.hi>=0?0:fl(std::min(a,b),D),ce(std::max(a,b),D));
}
inline Z floorroot(W x){
    require(x>0 && x<=W(D)*LIM);
    // The floating proposal is only a search aid. The exact square
    // comparisons below are the certificate.
    long double z=std::sqrt((long double)x);
    require(z>=0 && z<1.0e18L);
    Z a=(Z)z;
    while(W(a)*a>x)--a;
    while(W(a+1)*(a+1)<=x)++a;
    require(W(a)*a<=x && W(a+1)*(a+1)>x);
    return a;
}
inline I root(I x){return I::box(floorroot(W(x.lo)*D),floorroot(W(x.hi)*D)+1);}
inline I high(I a,I b){return I::box(std::max(a.lo,b.lo),std::max(a.hi,b.hi));}
inline I low(I a,I b){return I::box(std::min(a.lo,b.lo),std::min(a.hi,b.hi));}
inline I span(I a,I b){return I::box(std::min(a.lo,b.lo),std::max(a.hi,b.hi));}
inline I meet(I a,I b){return I::box(std::max(a.lo,b.lo),std::min(a.hi,b.hi));}
inline I high(I a,I b,I c){return high(high(a,b),c);}
inline I span(I a,I b,I c){return span(span(a,b),c);}
inline I mag(I a){return high(a,-a);}
using Vec=std::array<I,3>;
inline Vec beta(Vec m,Vec t){
    Vec v;
    for(int k=0;k<3;++k){
        int i=(k+1)%3,j=(k+2)%3;
        v[k]=(m[i]/t[i]+m[j]/t[j]-m[k]/t[k])/2;
    }
    return v;
}
inline I poly_asin(I y){return 1+y*(Q(1,6)+y*(Q(3,40)+y*(Q(5,112)+y*Q(35,1152))));}
''',

'tangent.cpp': r'''// Two angular tangents and a clipped residual budget. The input box enclosures are supplied
// by the Python homogeneous-form and cubic-ratio verifier.
#include "exact.hpp"
#include <vector>
struct Cell{
    Vec s,t,m,B,hc,zc,H={{Q(-1,2),1,Q(-1,2)}},Z0={{-1,0,1}};
    I e,X,d1,C,G,h,U,l,Hmax,r;
    Cell(const Z *data){
        int cursor=0;
        auto read=[&](){cursor+=2;return I::box(data[cursor-2],data[cursor-1]);};
        for(auto& x:s)x=read();
        for(auto& x:t)x=read();
        e=read();X=read();d1=read();
        for(auto& x:m)x=read();
        for(auto& x:B)x=read();
        C=read();require(C.lo>0 && C.lo==C.hi && e.lo>0);
        G=t[0]*t[1]*t[2]*e;
        require(G.lo>0);
        Vec bz=beta(Z0,t),bh=beta(H,t);
        for(int j=0;j<3;++j){
            require(m[j].lo>0 && s[j].lo>0);
            zc[j]=bz[j]/B[j];hc[j]=bh[j]/B[j];
            Hmax=high(Hmax,hc[j]);r=high(r,-hc[j]);
        }
        I u1=sq(d1)-e*t[1]*sq(X)/(t[0]*t[2]);
        I g=(-X)*(2-s[1])*(1-e*t[1]/(t[0]*t[2]))/2;
        h=(sq(s[0])+sq(s[2]))/2-sq(s[1])/4-e*(t[0]*t[2]/t[1]+t[0]+t[2]+t[1]*sq(X)/(t[0]*t[2]))/4;
        l=-g/h;U=u1+g*l;
    }
};
struct Sign:Cell{
    I a,side,umin,umax;
    int sig;
    Vec cf,Rmin,Rmax,M,pp;
    std::vector<I> end,sidebound;
    std::vector<Vec> R;
    std::pair<Vec,Vec> mass(I du)const{
        I tilt=l*sig*a+du;
        Vec n,bn,bz=beta(Z0,t),bh=beta(H,t);
        for(int u=0;u<3;++u){
            n[u]=m[u]+sig*a*Z0[u]+tilt*H[u];
            bn[u]=B[u]+sig*a*bz[u]+tilt*bh[u];
            require(n[u].lo>0 && bn[u].lo>0);
        }
        return {n,bn};
    }
    Sign(const Cell& cell,I magnitude,int direction,I cap):Cell(cell),a(magnitude),side(-direction*cap),sig(direction){
        I q=1+a*side;require(a.lo>0 && q.lo>0);
        I den=h-C*r*Hmax;
        umax=C*(Hmax+r*q)/den;umin=-C*(r+Hmax*q)/den;
        mass(span(umin,umax));
        for(int j=0;j<3;++j)cf[j]=sig*(zc[j]+l*hc[j]);
        I slope=sig==1?(hc[1]-hc[2])/(cf[1]-cf[2]):(hc[2]-hc[0])/(cf[2]-cf[0]);
        I v=hc[2]+slope*(side-cf[2]);
        require((sig*slope).hi<0);
        int k=sig==1?0:1;
        require((sig*(hc[k]-v-slope*(cf[k]-side))).lo>=0);
        require((sig*(-v+slope*side)).lo>=0);
        end={-r,Hmax};
        if((v+r).lo>=0 && (Hmax-v).lo>=0)end[sig==1?0:1]=v;
        sidebound={side,side};
        I qmin=q;
        // The negative orientation admits a tighter linear upper bound
        // near the low end of t, through vertices 1 and 2.
        if(sig==-1 && (cf[2]-cf[1]).lo>0 && (hc[2]-hc[1]).lo>0
                    && (side-cf[1]).lo>0 && (cf[2]-side).lo>0){
            I slope2=(cf[2]-cf[1])/(hc[2]-hc[1]);
            I corner=hc[1]+(side-cf[1])/slope2;
            require((cf[1]+slope2*(hc[0]-hc[1])-cf[0]).lo>0);
            require((cf[1]-slope2*hc[1]).lo>0);
            require(hc[1].hi<0 && (hc[0]-hc[1]).lo>0 && (end.back()-corner).lo>0);
            I base=1+a*(cf[1]-slope2*hc[1]);
            for(int j=0;j<3;++j)require((1-a*slope2*hc[j]+C*base*sq(hc[j])/h).lo>0);
            qmin=1+a*cf[1];require(qmin.lo>0);
            end={hc[1],corner,end.back()};
            sidebound={cf[1],side,side};
        }
        for(size_t idx=0;idx<end.size();idx++){
            I u=end[idx];Vec row;
            for(int j=0;j<3;++j)row[j]=(1+a*sidebound[idx]+C*sq(u)/h)/(1+C*u*hc[j]/h);
            R.push_back(row);
        }
        for(int j=0;j<3;++j){
            Rmax[j]=R[0][j];
            for(auto const& row:R)Rmax[j]=high(Rmax[j],row[j]);
            Rmin[j]=qmin/(1+C*high(end.front()*hc[j],end.back()*hc[j])/h);
            M[j]=span(Rmin[j],Rmax[j]);pp[j]=M[j]*hc[j];
        }
    }
    // A strict lower bound on the gain/loss ratio, clipped at 100.
    Z cut(int k,I L,I eta,I tau,I iv,I c,Vec n,Vec bn,I tan,bool alternate,int start,int stop,int steps) const{
        int i=2-k,j=1;
        I x=tau,q=1,t0=k==0?-tau:tau;
        I Emax=Rmax[k]*C*L.h()/(B[k]*t[i]*t[j]*bn[k]);
        I dmax=(Emax/(s[k]+root(sq(s[k])-Emax))).h();
        require((s[j]-e).lo>0);
        if(k==2){

            I floor2=sq(s[j]-e)-sq((high(0,X)+dmax)/iv);
            I factor=poly_asin(high(0,floor2)/sq(s[j]));
            I rr=(2*sq(iv)*(X+tau)*factor/(Q(22,7)*s[j])).l();
            rr=(rr/root(1+sq(rr/iv))).l();
            require(0<=rr.lo && rr.hi<D);
            q=(1-rr)/(1+rr);
            x=high(0,(X-rr*(s[j]-e))/(1+rr));
        }
        if(tan.lo>0){
            // A tangent below the cubic improvement; X and the angular
            // coefficient used to choose the base remain unchanged.
            I major=(e+Q(2,5)*mag(tau))/(1-Q(2,5));
            I eta3=sq(iv)/(6*sq(s[j]));
            I linear=1+3*eta3*sq(tan),shift=2*eta3*sq(tan)*tan;
            I Mnew=(X+tau+(k==0?shift:-shift))/linear;
            require(Mnew.lo>0);
            tau=Mnew-X;
            if(k==0)x=tau;
            else require((Mnew-X+x-(1-q)*dmax).lo>=0);
            t0=k==0?-tau:tau;
            I limit=(major-e)/(major+t0);
            c=low(low(c*linear,limit),Q(9,20)).l();
            require(c.lo>0);
        }
        if(k==2)require((e-2*dmax-X+c*(X+tau)).lo>=0);
        require((e-x-(1+q)*dmax).lo>0);
        require((e-dmax*(1+c)+c*t0).lo>0 && (e-2*dmax+t0).lo>0);
        I p,W0,slope,ew;
        bool nonlinear=k==0 && alternate;
        bool alternative=k==2 && alternate;
        if(k==0 && !nonlinear)require(tau.lo>=0);
        if(alternative){
            I U0=(e+c*t0)/(1-c);
            p=((2*s[i]-x-q*dmax)/(U0*(2*s[i]-U0))).l();
            require(p.lo>0 && (1-p*(q*e+x)/(1+q)).lo>0);
            require((2*(1+q)*(s[j]-e)*(1-p*x)-p*q*e*t[j]).lo>0);
        }
        if(nonlinear){
            I Ao=s[j]*(e-c*tau),J=s[j]+e-c*(X+tau);
            I disc=root(sq(J)-4*Ao);
            W0=2*Ao/(J+disc);
            require(W0.lo>0 && W0.hi<(s[j]*(1-c)).lo);
            slope=(s[j]*(1+c)-W0)/disc;
            require(slope.lo>=D);
            ew=2*c*(s[j]*tau-e*(X+tau))/(J+disc-2*e);
        }
        for(int u:{i,j})require((G*bn[u]-Rmax[u]*C/B[u]).lo>0);
        Z best=D*100;
        I m0;
        for(int t0idx=start;t0idx<=stop;t0idx++){
            I d=dmax*Q(t0idx,steps),r0=e-d;
            I am=d*(t[j]-e+d)/(r0*(t[j]+d));
            I U0=(e-d*(1+c)+c*t0)/(1-c);
            I bm=(c*(e+t0)-(1+c)*d)*(t[i]-U0)/((1-c)*U0*(2*s[i]-U0));
            if(nonlinear){
                I ww=W0-d*slope;
                require(ww.lo>0 && (U0-ww).lo>=0);
                am=(ew+d*slope)*(t[j]-ww)/(ww*(2*s[j]-ww));
            }else if(alternative){
                I ax=x+(1+q)*d;
                I other=(ax*(t[j]-e+ax)-e*t[j]*p*(x+q*d))/((e-ax)*(t[j]+ax));
                am=high(am,other);
            }else{
                I den=(2*s[i]-x-q*d)*t[j];
                I b2=((e-x)*(t[i]+t[j])-d*(q*t[j]+(2+q)*t[i])-am*t[i]*(t[j]-e+x+(2+q)*d))/den;
                bm=low(bm,b2);
            }
            I next=((1+am)*t[i]*n[j]+(1-bm)*t[j]*n[i]).l();
            require(next.lo>0);
            if(t0idx==start)m0=next;
            I old=m0;m0=high(m0,next).l();
            I E=d*(2*s[k]-d);
            I gain=G*(bm*B[j]*(1+a*cf[j])-am*B[i]*(1+a*cf[i]))+old*E;
            I hh=(bm*B[j]*hc[j]-am*B[i]*hc[i])*G/h;
            I y=(2+am-bm)/B[k]+hh*hc[k];
            I v=(am+bm)/B[j]+hh*hc[j];
            I w=-(am+bm)/B[i]+hh*hc[i];
            require(y.lo>0);
            for(size_t idx=0;idx<end.size();++idx){
                I rk=R[idx][k]*y,rc=high(0,R[idx][j]*v,R[idx][i]*w);
                I loss=C*(rc+L*(rk-rc)+eta*(high(R[idx][i]*w,Rmin[i]*w)-rc)-end[idx]*hh);
                Z den=std::max(loss.hi,Z(100000));
                require(gain.lo>den);
                best=std::min(best,narrow(std::min(W(100)*D,fl(W(gain.lo)*D,den))));
            }
        }
        return best;
    }
    Z part(I lower,I upper,I proposed)const{
        require(lower.lo>=0 && lower.hi<upper.lo && upper.hi<=D);
        I tau=high(low(proposed,(Q(79,100)*e.l()).l()),-X.l());
        require((X+tau).lo>=0);
        I m0=low(s[0],s[2])-(e+Q(2,5)*mag(tau))/(1-Q(2,5));
        require((2*m0-s[1]).lo>0);
        I iv=root(1-sq(s[1])/(4*sq(m0)));
        Z ans=D*100;
        for(int k:{2,0}){
            int i=2-k;
            I L=k==2?span(lower,upper):span(0,1-lower);
            I eta=k==2?I(0):lower;
            I support=-1000;
            for(size_t idx=0;idx<end.size();++idx){
                Vec w;
                for(int j=0;j<3;++j)w[j]=high(-R[idx][j]*cf[j],-Rmin[j]*cf[j]);
                I rest=high(0,w[1],w[i]);
                for(I u:{L.l(),L.h()}){
                    require((u+eta).hi<=D);
                    support=high(support,sidebound[idx]+u*w[k]+eta*w[i]+(1-u-eta)*rest);
                }
            }
            I z=root(U-C/a*support).l();
            I c=low(Q(2,5),2*z*iv/(Q(22,7)*s[1])*poly_asin(sq(z)/sq(s[1]))).l();
            require(c.lo>0);
            I bounds=span(0,pp[1],pp[i]);
            I du0=span(L.l()*pp[k]+eta*pp[i]+(1-L.l()-eta)*bounds,
                       L.h()*pp[k]+eta*pp[i]+(1-L.h()-eta)*bounds);
            I du=meet(span(umin,umax),C*(span(end.front(),end.back())-du0)/h);
            auto [n,bn]=mass(du);
            auto run=[&](I tan){
                auto test=[&](bool alt,int start,int stop,int steps){return cut(k,L,eta,tau,iv,c,n,bn,tan,alt,start,stop,steps);};
                try{return test(false,0,2,2);}
                catch(Reject){
                    if(k==0)return test(true,0,2,2);
                    try{return test(true,0,2,2);}
                    catch(Reject){return std::min(test(true,0,1,4),test(false,1,4,4));}
                }
            };
            Z val;
            try{val=run(k==2?Q(11,100):Q(16,100));}
            catch(Reject){
                try{val=run(k==2?Q(7,100):Q(12,100));}
                catch(Reject){val=run(0);}
            }
            ans=std::min(ans,val);
        }
        return ans;
    }
};
extern "C" Z verify_cell(const Z *data,const Z *par){
    try{
        Cell cell(data);
        I cap=I::at(*par++);
        Z best=100*D;
        for(int sig:{1,-1}){
            Sign ctx(cell,I::at(*par++),sig,cap);
            Z count=*par++;require(count>0 && count<=100);
            I left=0;
            for(int j=0;j<count;++j){
                I right=I::at(*par++),tau=I::at(*par++);
                best=std::min(best,ctx.part(left,right,tau));
                left=right;
            }
            require(left.lo==D);
        }
        return best;
    }catch(Reject){return 0;}
}
''',

'full.cpp': r'''// Three chord bases and the complete slice of normalized charges. The input box enclosures are supplied
// by the Python homogeneous-form and cubic-ratio verifier.
#include "exact.hpp"
#include <vector>
struct Cell{
    Vec s,t,m,B,hc,zc,H={{Q(-1,2),1,Q(-1,2)}},Z0={{-1,0,1}};
    I e,X,d1,C,G,h,U,l,Hmax,r;
    Cell(const Z *data){
        int cursor=0;
        auto read=[&](){cursor+=2;return I::box(data[cursor-2],data[cursor-1]);};
        for(auto& x:s)x=read();
        for(auto& x:t)x=read();
        e=read();X=read();d1=read();
        for(auto& x:m)x=read();
        for(auto& x:B)x=read();
        C=read();require(C.lo>0 && C.lo==C.hi && e.lo>0);
        G=t[0]*t[1]*t[2]*e;
        require(G.lo>0);
        Vec bz=beta(Z0,t),bh=beta(H,t);
        for(int j=0;j<3;++j){
            require(m[j].lo>0 && s[j].lo>0);
            zc[j]=bz[j]/B[j];hc[j]=bh[j]/B[j];
            Hmax=high(Hmax,hc[j]);r=high(r,-hc[j]);
        }
        I u1=sq(d1)-e*t[1]*sq(X)/(t[0]*t[2]);
        I g=(-X)*(2-s[1])*(1-e*t[1]/(t[0]*t[2]))/2;
        h=(sq(s[0])+sq(s[2]))/2-sq(s[1])/4-e*(t[0]*t[2]/t[1]+t[0]+t[2]+t[1]*sq(X)/(t[0]*t[2]))/4;
        l=-g/h;U=u1+g*l;
    }
};
struct Sign:Cell{
    I a,side,umin,umax,mu=I::box(0,D);
    int sig;
    Vec cf,Rmin,Rmax,M,pp;
    std::vector<I> end,sidebound;
    std::vector<Vec> R;
    std::pair<Vec,Vec> mass(I du)const{
        I tilt=l*sig*a+du;
        Vec n,bn,bz=beta(Z0,t),bh=beta(H,t);
        for(int u=0;u<3;++u){
            n[u]=m[u]+sig*a*Z0[u]+tilt*H[u];
            bn[u]=B[u]+sig*a*bz[u]+tilt*bh[u];
            require(n[u].lo>0 && bn[u].lo>0);
        }
        return {n,bn};
    }
    Sign(const Cell& cell,I magnitude,int direction,I cap):Cell(cell),a(magnitude),side(-direction*cap),sig(direction){
        I q=1+a*side;require(a.lo>0 && q.lo>0);
        I den=h-C*r*Hmax;
        umax=C*(Hmax+r*q)/den;umin=-C*(r+Hmax*q)/den;
        mass(span(umin,umax));
        for(int j=0;j<3;++j)cf[j]=sig*(zc[j]+l*hc[j]);
        I slope=sig==1?(hc[1]-hc[2])/(cf[1]-cf[2]):(hc[2]-hc[0])/(cf[2]-cf[0]);
        I v=hc[2]+slope*(side-cf[2]);
        require((sig*slope).hi<0);
        int k=sig==1?0:1;
        require((sig*(hc[k]-v-slope*(cf[k]-side))).lo>=0);
        require((sig*(-v+slope*side)).lo>=0);
        end={-r,Hmax};
        if((v+r).lo>=0 && (Hmax-v).lo>=0)end[sig==1?0:1]=v;
        sidebound={side,side};
        I qmin=q;
        // The negative orientation admits a tighter linear upper bound
        // near the low end of t, through vertices 1 and 2.
        if(sig==-1 && (cf[2]-cf[1]).lo>0 && (hc[2]-hc[1]).lo>0
                    && (side-cf[1]).lo>0 && (cf[2]-side).lo>0){
            I slope2=(cf[2]-cf[1])/(hc[2]-hc[1]);
            I corner=hc[1]+(side-cf[1])/slope2;
            require((cf[1]+slope2*(hc[0]-hc[1])-cf[0]).lo>0);
            require((cf[1]-slope2*hc[1]).lo>0);
            require(hc[1].hi<0 && (hc[0]-hc[1]).lo>0 && (end.back()-corner).lo>0);
            I base=1+a*(cf[1]-slope2*hc[1]);
            for(int j=0;j<3;++j)require((1-a*slope2*hc[j]+C*base*sq(hc[j])/h).lo>0);
            qmin=1+a*cf[1];require(qmin.lo>0);
            end={hc[1],corner,end.back()};
            sidebound={cf[1],side,side};
        }
        bool hold1=false;
        if(sig==1 && (cf[0]-cf[2]).lo>0 && (hc[2]-hc[0]).lo>0
                   && (side-cf[2]).lo>0 && (cf[0]-side).lo>0){
            I slope2=-(cf[0]-cf[2])/(hc[2]-hc[0]);
            I corner=hc[2]+(cf[2]-side)/(-slope2);
            require((cf[2]+slope2*(hc[1]-hc[2])-cf[1]).lo>0);
            require((cf[2]-slope2*hc[2]).lo>0);
            require(hc[2].lo>0 && (hc[2]-hc[1]).lo>0 && (corner-end.front()).lo>0);
            I base=1+a*(cf[2]-slope2*hc[2]);
            for(int j=0;j<3;++j){
                if((1-a*slope2*hc[j]+C*base*sq(hc[j])/h).lo>0)continue;
                require(j==1);
                I tspan=span(corner,hc[2]);
                require((a*slope2+2*C*tspan/h+sq(C/h)*hc[j]*sq(tspan)-C*base*hc[j]/h).hi<0);
                hold1=true;
            }
            qmin=1+a*cf[2];require(qmin.lo>0);
            end={end.front(),corner,hc[2]};
            sidebound={side,side,cf[2]};
        }
        for(size_t idx=0;idx<end.size();idx++){
            I u=end[idx];Vec row;
            for(int j=0;j<3;++j)row[j]=(1+a*sidebound[idx]+C*sq(u)/h)/(1+C*u*hc[j]/h);
            if(hold1 && idx==2)row[1]=R[1][1];
            R.push_back(row);
        }
        for(int j=0;j<3;++j){
            Rmax[j]=R[0][j];
            for(auto const& row:R)Rmax[j]=high(Rmax[j],row[j]);
            Rmin[j]=qmin/(1+C*high(end.front()*hc[j],end.back()*hc[j])/h);
            M[j]=span(Rmin[j],Rmax[j]);pp[j]=M[j]*hc[j];
        }
    }
    // A strict lower bound on the gain/loss ratio, clipped at 100.
    Z cut(int base,bool shortside,I L,I tau,I iv,I c,I z,Vec n,Vec bn,I tan,bool alternate,int start,int stop,int steps) const{
        int i=2-base,j=shortside?base:1,k=shortside?1:base;
        I x=tau,q=1,t0=base==0?-tau:tau;
        I masscap=k==2?L.h():(1-L.l())*(k==1?1-mu.l():mu.h());
        I Emax=Rmax[k]*C*masscap/(B[k]*t[i]*t[j]*bn[k]);
        I dmax=(Emax/(s[k]+root(sq(s[k])-Emax))).h();
        require((s[j]-e).lo>0);
        if(shortside){
            require(tan.hi==0);
            q=0;
            if(base==0)x=high(0,(e+tau)/2);
            else{
                I S=s[1];
                I floor2=sq(S-dmax)-sq(high(0,X+e)/iv);
                I factor=poly_asin(high(0,floor2)/sq(S));
                I rr=(2*sq(iv)*(X+tau)*factor/(Q(22,7)*S)).l();
                rr=(rr/root(1+sq(rr/iv))).l();
                require(0<=rr.lo && rr.hi<D && (S-dmax).lo>0);
                x=high(0,(e+X-rr*(S-dmax))/2);
                require((e-dmax-X+c*(X+tau)).lo>=0);
            }
        }else if(k==2){
            I floor2=sq(s[j]-e)-sq((high(0,X)+dmax)/iv);
            I factor=poly_asin(high(0,floor2)/sq(s[j]));
            I rr=(2*sq(iv)*(X+tau)*factor/(Q(22,7)*s[j])).l();
            rr=(rr/root(1+sq(rr/iv))).l();
            require(0<=rr.lo && rr.hi<D);
            q=(1-rr)/(1+rr);
            x=high(0,(X-rr*(s[j]-e))/(1+rr));
        }
        if(tan.lo>0){
            // A tangent below the cubic improvement; X and the angular
            // coefficient used to choose the base remain unchanged.
            I major=(e+Q(2,5)*mag(tau))/(1-Q(2,5));
            I arg=sq(iv*tan*poly_asin(sq(z)/sq(s[1]))/s[1]);
            I linear=1/root(1-arg),shift=tan*(linear-poly_asin(arg));
            I Mnew=(X+tau+(k==0?shift:-shift))/linear;
            require(Mnew.lo>0);
            tau=Mnew-X;
            if(k==0)x=tau;
            else require((Mnew-X+x-(1-q)*dmax).lo>=0);
            t0=k==0?-tau:tau;
            I limit=(major-e)/(major+t0);
            c=low(low(c*linear,limit),Q(9,20)).l();
            require(c.lo>0);
        }
        if(k==2)require((e-2*dmax-X+c*(X+tau)).lo>=0);
        require((e-x-(1+q)*dmax).lo>0);
        require((e-dmax*(1+c)+c*t0).lo>0 && (e-2*dmax+t0).lo>0);
        I p,W0,slope,ew;
        bool nonlinear=k==0 && alternate;
        bool alternative=k!=0 && alternate;
        if(k==0 && !nonlinear)require(tau.lo>=0);
        if(alternative){
            I U0=(e+c*t0)/(1-c);
            p=((2*s[i]-x-q*dmax)/(U0*(2*s[i]-U0))).l();
            require(p.lo>0 && (1-p*(q*e+x)/(1+q)).lo>0);
            require((2*(1+q)*(s[j]-e)*(1-p*x)-p*q*e*t[j]).lo>0);
        }
        if(nonlinear){
            I Ao=s[j]*(e-c*tau),J=s[j]+e-c*(X+tau);
            I disc=root(sq(J)-4*Ao);
            W0=2*Ao/(J+disc);
            require(W0.lo>0 && W0.hi<(s[j]*(1-c)).lo);
            slope=(s[j]*(1+c)-W0)/disc;
            require(slope.lo>=D);
            ew=2*c*(s[j]*tau-e*(X+tau))/(J+disc-2*e);
        }
        for(int u:{i,j})require((G*bn[u]-Rmax[u]*C/B[u]).lo>0);
        Z best=D*100;
        I m0;
        for(int t0idx=start;t0idx<=stop;t0idx++){
            I d=dmax*Q(t0idx,steps),r0=e-d;
            I am=d*(t[j]-e+d)/(r0*(t[j]+d));
            I U0=(e-d*(k==1?I(1):(1+c))+c*t0)/(1-c);
            I bm=(c*(e+t0)-(k==1?I(1):(1+c))*d)*(t[i]-U0)/((1-c)*U0*(2*s[i]-U0));
            if(nonlinear){
                I ww=W0-d*slope;
                require(ww.lo>0 && (U0-ww).lo>=0);
                am=(ew+d*slope)*(t[j]-ww)/(ww*(2*s[j]-ww));
            }else if(alternative){
                I ax=x+(1+q)*d;
                I other=(ax*(t[j]-e+ax)-e*t[j]*p*(x+q*d))/((e-ax)*(t[j]+ax));
                am=high(am,other);
            }else{
                I den=(2*s[i]-x-q*d)*t[j];
                I b2=((e-x)*(t[i]+t[j])-d*(q*t[j]+(2+q)*t[i])-am*t[i]*(t[j]-e+x+(2+q)*d))/den;
                bm=low(bm,b2);
            }
            I next=((1+am)*t[i]*n[j]+(1-bm)*t[j]*n[i]).l();
            require(next.lo>0);
            if(t0idx==start)m0=next;
            I old=m0;m0=high(m0,next).l();
            I E=d*(2*s[k]-d);
            I gain=G*(bm*B[j]*(1+a*cf[j])-am*B[i]*(1+a*cf[i]))+old*E;
            I hh=(bm*B[j]*hc[j]-am*B[i]*hc[i])*G/h;
            I y=(2+am-bm)/B[k]+hh*hc[k];
            I v=(am+bm)/B[j]+hh*hc[j];
            I w=-(am+bm)/B[i]+hh*hc[i];
            require(y.lo>0);
            for(size_t idx=0;idx<end.size();++idx){
                Vec coeff,vals;
                coeff[k]=y;coeff[j]=v;coeff[i]=w;
                for(int l0=0;l0<3;++l0)vals[l0]=high(coeff[l0]*R[idx][l0],coeff[l0]*Rmin[l0]);
                I rest=high(vals[1],0);
                I rc=high(mu.l()*vals[0]+(1-mu.l())*rest,mu.h()*vals[0]+(1-mu.h())*rest);
                I loss=C*(high(L.l()*vals[2]+(1-L.l())*rc,L.h()*vals[2]+(1-L.h())*rc)-end[idx]*hh);
                Z den=std::max(loss.hi,Z(100000));
                require(gain.lo>den);
                best=std::min(best,narrow(std::min(W(100)*D,fl(W(gain.lo)*D,den))));
            }
        }
        return best;
    }
    Z prove(I lo,I hi,I proposal,int depth=0){
        // Try the entire second coordinate first.
        mu=I::box(0,D);
        try{return part(lo,hi,proposal);}
        catch(Reject){}
        I split=Q(43,100);
        Z val=100*D;
        bool valid=true;
        for(int k=0;k<2;++k){
            mu=k==0?span(0,split):span(split,1);
            I center=(lo+hi)/2;
            I shift= k==0?
                (sig==1?low(Q(12,100),Q(24,1000)+center*Q(103,1000)):
                    low(Q(70,1000),Q(16,1000)+center*Q(102,1000))):
                (sig==1?Q(-41,1000)+center*Q(150,1000):
                          Q(-45,1000)+center*Q(124,1000));
            try{val=std::min(val,part(lo,hi,shift.l()));}
            catch(Reject){
                try{val=std::min(val,part(lo,hi,proposal));}
                catch(Reject){ valid=false;break; }
            }
        }
        if(valid)return val;
        require(depth<1);
        I med=((lo+hi)/2).l();
        Z lowval=prove(lo,med,proposal,depth+1);
        Z highval=prove(med,hi,proposal,depth+1);
        return std::min(lowval,highval);
    }
    Z part(I lower,I upper,I proposed)const{
        require(lower.lo>=0 && lower.hi<upper.lo && upper.hi<=D);
        I tau=high(low(proposed,(Q(97,100)*e.l()).l()),-X.l());
        require((X+tau).lo>=0);
        I m0=low(s[0],s[2])-(e+Q(2,5)*mag(tau))/(1-Q(2,5));
        require((2*m0-s[1]).lo>0);
        I iv=root(1-sq(s[1])/(4*sq(m0)));
        Z ans=D*100;
        I L=span(lower,upper);
        I support=-1000;
        for(size_t idx=0;idx<end.size();++idx){
            Vec w;
            for(int j=0;j<3;++j)w[j]=high(-R[idx][j]*cf[j],-Rmin[j]*cf[j]);
            I v=high(0,w[1]);
            I rest=high(mu.l()*w[0]+(1-mu.l())*v,mu.h()*w[0]+(1-mu.h())*v);
            for(I u:{lower,upper})support=high(support,sidebound[idx]+u*w[2]+(1-u)*rest);
        }
        I z=root(U-C/a*support).l();
        I c=low(Q(2,5),2*z*iv/(Q(22,7)*s[1])*poly_asin(sq(z)/sq(s[1]))).l();
        require(c.lo>0);
        I zz=span(0,pp[1]);
        I bounds=span(mu.l()*pp[0]+(1-mu.l())*zz,mu.h()*pp[0]+(1-mu.h())*zz);
        I du0=span(lower*pp[2]+(1-lower)*bounds,upper*pp[2]+(1-upper)*bounds);
        I du=meet(span(umin,umax),C*(span(end.front(),end.back())-du0)/h);
        auto [n,bn]=mass(du);
        for(int k:{2,0}){
            auto run=[&](I tan,bool shortside){
                auto test=[&](bool alt,int start,int stop,int steps){return cut(k,shortside,L,tau,iv,c,z,n,bn,tan,alt,start,stop,steps);};
                try{return test(false,0,2,2);}
                catch(Reject){
                    if(k==0 && !shortside)return test(true,0,2,2);
                    try{return test(true,0,2,2);}
                    catch(Reject){return std::min(test(true,0,1,4),test(false,1,4,4));}
                }
            };
            Z val;
            try{val=run(k==2?Q(15,100):Q(18,100),false);}
            catch(Reject){
                try{val=run(0,true);}
                catch(Reject){
                    try{val=run(k==2?Q(10,100):Q(13,100),false);}
                    catch(Reject){val=run(0,false);}
                }
            }
            ans=std::min(ans,val);
        }
        return ans;
    }
};
extern "C" Z verify_cell(const Z *data,const Z *par){
    try{
        Cell cell(data);
        I cap=I::at(*par++);
        Z best=100*D;
        for(int sig:{1,-1}){
            Sign ctx(cell,I::at(*par++),sig,cap);
            Z count=*par++;require(count>0 && count<=100);
            I left=0;
            for(int j=0;j<count;++j){
                I right=I::at(*par++),tau=I::at(*par++);
                best=std::min(best,ctx.prove(left,right,tau));
                left=right;
            }
            require(left.lo==D);
        }
        return best;
    }catch(Reject){return 0;}
}
''',

'continued.cpp': r'''// G07. Continuous preliminary centering and optional changes after the comparison.
// The input box enclosures are supplied
// by the Python homogeneous-form and cubic-ratio verifier.
#include "exact.hpp"
#include <vector>
struct Cell{
    Vec s,t,m,B,hc,zc,H={{Q(-1,2),1,Q(-1,2)}},Z0={{-1,0,1}};
    I e,X,d1,C,G,h,U,l,Hmax,r;
    Cell(const Z *data){
        int cursor=0;
        auto read=[&](){cursor+=2;return I::box(data[cursor-2],data[cursor-1]);};
        for(auto& x:s)x=read();
        for(auto& x:t)x=read();
        e=read();X=read();d1=read();
        for(auto& x:m)x=read();
        for(auto& x:B)x=read();
        C=read();require(C.lo>0 && C.lo==C.hi && e.lo>0);
        G=t[0]*t[1]*t[2]*e;
        require(G.lo>0);
        Vec bz=beta(Z0,t),bh=beta(H,t);
        for(int j=0;j<3;++j){
            require(m[j].lo>0 && s[j].lo>0);
            zc[j]=bz[j]/B[j];hc[j]=bh[j]/B[j];
            Hmax=high(Hmax,hc[j]);r=high(r,-hc[j]);
        }
        I u1=sq(d1)-e*t[1]*sq(X)/(t[0]*t[2]);
        I g=(-X)*(2-s[1])*(1-e*t[1]/(t[0]*t[2]))/2;
        h=(sq(s[0])+sq(s[2]))/2-sq(s[1])/4-e*(t[0]*t[2]/t[1]+t[0]+t[2]+t[1]*sq(X)/(t[0]*t[2]))/4;
        l=-g/h;U=u1+g*l;
    }
};
struct Sign:Cell{
    I pre,thresh;
    std::vector<I> rootEnd,rootSide;
    I limited,caplo=-1000,caphi=1000;
    bool hold=false;
    I a,side,umin,umax,mu=I::box(0,D);
    int sig; I xspan; Vec endpoints[2],wide;
    Vec cf,Rmin,Rmax,M,pp;
    std::vector<I> end,sidebound;
    std::vector<Vec> R;
    std::pair<Vec,Vec> mass(I du)const{
        I tilt=l*sig*a+du-pre;
        Vec n,bn,bz=beta(Z0,t),bh=beta(H,t);
        for(int u=0;u<3;++u){
            n[u]=m[u]+sig*a*Z0[u]+tilt*H[u];
            bn[u]=B[u]+sig*a*bz[u]+tilt*bh[u];
            require(n[u].lo>0 && bn[u].lo>0);
        }
        return {n,bn};
    }
    Sign(const Cell& cell,I magnitude,int direction,I cap,I shift,I limit):Cell(cell),pre(shift),thresh(limit),a(magnitude),side(-direction*cap),sig(direction){
        I q=1+a*side;require(a.lo>0 && q.lo>0);

        require(pre.lo>=0 && pre.hi<D && thresh.lo==D && thresh.hi==D);
        if(pre.hi!=0){
            for(int j=0;j<3;++j)require((m[j]-pre*H[j]).lo>0 && (1-pre*hc[j]).lo>0);
            C=C*(1-pre*thresh);require(C.lo>0);
        }
        I rm=r/(1+pre*r),hm=Hmax/(1-pre*Hmax);
        umax=C*(Hmax+rm*(q-pre*Hmax))/(h-C*rm*Hmax);
        umin=-C*(r+hm*(q+pre*r))/(h-C*hm*r);
        require((h-C*rm*Hmax).lo>0 && (h-C*hm*r).lo>0);
        require(umax.lo>0 && umin.hi<0 && (1+rm*(umax-pre)).lo>0 && (1-hm*(umin-pre)).lo>0);
        mass(span(umin,umax));
        for(int j=0;j<3;++j)cf[j]=sig*(zc[j]+l*hc[j]);
        I slope=sig==1?(hc[1]-hc[2])/(cf[1]-cf[2]):(hc[2]-hc[0])/(cf[2]-cf[0]);
        I v=hc[2]+slope*(side-cf[2]);
        require((sig*slope).hi<0);
        int k=sig==1?0:1;
        require((sig*(hc[k]-v-slope*(cf[k]-side))).lo>=0);
        require((sig*(-v+slope*side)).lo>=0);
        end={-r,Hmax};
        require(r.hi<1000*D && Hmax.hi<1000*D);
        if((v+r).lo>=0 && (Hmax-v).lo>=0)end[sig==1?0:1]=v;
        sidebound={side,side};
        I qmin=q;
        // The negative orientation admits a tighter linear upper bound
        // near the low end of t, through vertices 1 and 2.
        if(sig==-1 && (cf[2]-cf[1]).lo>0 && (hc[2]-hc[1]).lo>0
                    && (side-cf[1]).lo>0 && (cf[2]-side).lo>0){
            I slope2=(cf[2]-cf[1])/(hc[2]-hc[1]);
            I corner=hc[1]+(side-cf[1])/slope2;
            require((cf[1]+slope2*(hc[0]-hc[1])-cf[0]).lo>0);
            require((cf[1]-slope2*hc[1]).lo>0);
            require(hc[1].hi<0 && (hc[0]-hc[1]).lo>0);
            if((end.back()-corner).lo>0){
            I base=1+a*(cf[1]-slope2*hc[1]);
            for(int j=0;j<3;++j)require(((1-pre*hc[j])*(1-a*slope2*hc[j])+C*base*sq(hc[j])/h).lo>0);
            qmin=1+a*cf[1];require(qmin.lo>0);
            end={hc[1],corner,end.back()};
            sidebound={cf[1],side,side};
            }
        }
        bool hold1=false;
        if(sig==1 && (cf[0]-cf[2]).lo>0 && (hc[2]-hc[0]).lo>0
                   && (side-cf[2]).lo>0 && (cf[0]-side).lo>0){
            I slope2=-(cf[0]-cf[2])/(hc[2]-hc[0]);
            I corner=hc[2]+(cf[2]-side)/(-slope2);
            require((cf[2]+slope2*(hc[1]-hc[2])-cf[1]).lo>0);
            require((cf[2]-slope2*hc[2]).lo>0);
            require(hc[2].lo>0 && (hc[2]-hc[1]).lo>0 && (corner-end.front()).lo>0);
            I base=1+a*(cf[2]-slope2*hc[2]);
            for(int j=0;j<3;++j){
                if(((1-pre*hc[j])*(1-a*slope2*hc[j])+C*base*sq(hc[j])/h).lo>0)continue;
                require(j==1);
                I tspan=span(corner,hc[2]);
                require(((1-pre*hc[j])*(a*slope2-pre+2*C*tspan/h)+sq(C/h)*hc[j]*sq(tspan)-C*base*hc[j]/h).hi<0);
                hold1=true;
            }
            qmin=1+a*cf[2];require(qmin.lo>0);
            end={end.front(),corner,hc[2]};
            sidebound={side,side,cf[2]};
        }
        for(size_t idx=0;idx<end.size();idx++){
            I u=end[idx];Vec row;
            qmin=low(qmin,1+a*sidebound[idx]-pre*u);require(qmin.lo>0);
            for(int j=0;j<3;++j)row[j]=(1+a*sidebound[idx]-pre*u+C*sq(u)/h)/(1-pre*hc[j]+C*u*hc[j]/h);
            if(hold1 && idx==2)row[1]=R[1][1];
            R.push_back(row);
        }
        hold=hold1;rootEnd=end;rootSide=sidebound;if(hold)limited=R[1][1];
        renorm();
    }
    void split(I left,I right){
        caplo=high(caplo,left);caphi=low(caphi,right);
        left=caplo;right=caphi;
        end=rootEnd;sidebound=rootSide;
        std::vector<I> ends,sides;std::vector<Vec> Rs;
        for(size_t j=1;j<end.size();++j){
            if(left.lo>end[j].hi || right.hi<end[j-1].lo)continue;
            I le=high(left,end[j-1]);I ri=low(right,end[j]);
            auto add=[&](I t0){
                I s0=span(sidebound[j-1],sidebound[j]);
                if((end[j]-end[j-1]).lo>0){
                    s0=sidebound[j-1]+(sidebound[j]-sidebound[j-1])*(t0-end[j-1])/(end[j]-end[j-1]);
                }
                Vec row;
                for(int u=0;u<3;u++)row[u]=(1+a*s0-pre*t0+C*sq(t0)/h)/(1-pre*hc[u]+C*t0*hc[u]/h);
                if(hold && j==2)row[1]=high(row[1],limited);
                ends.push_back(t0);sides.push_back(s0);Rs.push_back(row);
            };
            add(le);add(ri);
        }
        require(!ends.empty());
        end=ends;R=Rs;sidebound=sides;
        renorm();
    }
    void renorm(){
        I qmin=1+a*side;
        for(size_t j=0;j<end.size();j++)qmin=low(qmin,1+a*sidebound[j]-pre*end[j]);
        require(qmin.lo>0);
        for(int j=0;j<3;++j){
            Rmax[j]=R[0][j];
            for(auto const& row:R)Rmax[j]=high(Rmax[j],row[j]);
            Rmin[j]=qmin/(1-pre*hc[j]+C*high(end.front()*hc[j],end.back()*hc[j])/h);
            M[j]=span(Rmin[j],Rmax[j]);pp[j]=M[j]*hc[j];
        }
    }
    Z pressure(int i,int j,I wi,I wj,I L,I extra=0)const{
        int k=3-i-j;
        I am=wj-1,bm=1-wi;
        I gain=G*(bm*B[j]*(1-pre*hc[j]+a*cf[j])-am*B[i]*(1-pre*hc[i]+a*cf[i]));
        I hh=(bm*B[j]*hc[j]-am*B[i]*hc[i])*G/h;
        I y=(2+am-bm+extra)/B[k]+hh*hc[k];
        I v=(am+bm)/B[j]+hh*hc[j];
        I w=-(am+bm)/B[i]+hh*hc[i];
        Z best=D*100;
        for(size_t idx=0;idx<end.size();++idx){
            Vec coeff,vals;
            coeff[k]=y;coeff[j]=v;coeff[i]=w;
            for(int l0=0;l0<3;++l0)vals[l0]=high(coeff[l0]*R[idx][l0],coeff[l0]*Rmin[l0]);
            I rest=high(vals[1],0);
            I rc=high(mu.l()*vals[0]+(1-mu.l())*rest,mu.h()*vals[0]+(1-mu.h())*rest);
            I loss=C*(high(L.l()*vals[2]+(1-L.l())*rc,L.h()*vals[2]+(1-L.h())*rc)-end[idx]*hh);
            Z den=std::max(loss.hi,Z(100000));
            if(gain.lo<=den)return 0;
            best=std::min(best,narrow(std::min(W(100)*D,fl(W(gain.lo)*D,den))));
        }
        return best;
    }
    Z shifted(int i,int j,I wi,I wj,I wk,I L)const{
        int k=3-i-j;
        if(wi.lo>=D)return 0;
        auto const& nv=wide;
        I gain=G*(1-wi);
        I M=high((wi+wj)/nv[k],(wj-wi)/nv[j],(wi-wj)/nv[i]);
        Vec coeff,vals;
        coeff[i]=0;coeff[j]=M/B[j];coeff[k]=high(wk-wi,0)/(nv[k]*B[k]);
        Z best=D*100;
        for(size_t idx=0;idx<end.size();++idx){
            for(int l0=0;l0<3;++l0)vals[l0]=coeff[l0]*R[idx][l0];
            I rest=high(vals[1],0);
            I rc=high(mu.l()*vals[0]+(1-mu.l())*rest,mu.h()*vals[0]+(1-mu.h())*rest);
            I loss=C*high(L.l()*vals[2]+(1-L.l())*rc,L.h()*vals[2]+(1-L.h())*rc);
            Z den=std::max(loss.hi,Z(100000));
            if(gain.lo<=den)return 0;
            best=std::min(best,narrow(std::min(W(100)*D,fl(W(gain.lo)*D,den))));
        }
        return best;
    }
    Z support(int i,int j,I L,const std::vector<Vec>& hull)const{
        int k=3-i-j;
        I wi(0),wj(0);
        for(auto const& v:hull){
            if(v[k].lo)continue;
            if(v[j].lo==0)wi=high(wi,(1/v[i]).h());
            if(v[i].lo==0)wj=high(wj,(1/v[j]).h());
        }
        require(wi.lo>0 && wj.lo>0);
        std::array<std::pair<Z,Z>,6> memo;
        size_t used=0;
        auto hit=[&](I w,I y){
            require(w.lo==w.hi && y.lo==y.hi);
            std::pair<Z,Z> key{w.lo,y.lo};
            for(size_t idx=0;idx<used;idx++)if(memo[idx]==key)return Z(0);
            require(used<memo.size());memo[used++]=key;
            I wk=0;
            for(auto const& v:hull){
                I need=1-w*v[i]-y*v[j];
                if(need.hi>0){
                    if(!v[k].lo)return Z(0);
                    wk=high(wk,(need/v[k]).h());
                }
            }
            I adj=Q(1,1000000000000LL);
            require(w.lo>0 && y.lo>0 && wk.lo>0);
            w=w+adj;y=y+adj;wk=wk+adj;
            for(auto const& v:hull){
                // Explicit full vertex check in the mesh, before any recentering calculation.
                I control=w*v[i]+y*v[j]+wk*v[k];
                require(control.lo>=D);
            }
            I extra=0;
            for(auto const& nv:endpoints){
                I term=((wk-w)*nv[j]+(wk-y)*nv[i])/nv[k]-w-y;
                extra=high(extra,term.h());
            }
            if(Z answer=pressure(i,j,w,y,L,extra))return answer;
            if(Z answer=shifted(i,j,w,y,wk,L))return answer;
            return shifted(j,i,y,w,wk,L);
        };
        for(int mode:{0,1}){
            I w=wi,y=wj;
            for(auto const& v:hull){
                if(v[k].lo)continue;
                I need=1-w*v[i]-y*v[j];
                if(need.hi>0){
                    if(mode==0)w=(w+need/v[i]).h();
                    else y=(y+need/v[j]).h();
                }
            }
            try{if(Z value=hit(w,y))return value;}
            catch(Reject){}
            I wx=w,yy=y;
            for(auto const& nv:endpoints){
                I f=((nv[j]+nv[k])/(nv[i]+nv[j])).l();
                I g=((nv[i]+nv[k])/(nv[i]+nv[j])).l();
                for(auto const& v:hull){
                    if(!v[k].lo)continue;
                    I x=(v[i]+f*v[k]).l(),z=(v[j]+g*v[k]).l();
                    I need=1-w*x-y*z;
                    if(need.hi>0){
                        wx=high(wx,(w+need/x).h());
                        yy=high(yy,(y+need/z).h());
                    }
                }
            }
            try{if(Z value=hit(wx,y))return value;}
            catch(Reject){}
            try{if(Z value=hit(w,yy))return value;}
            catch(Reject){}
        }
        return 0;
    }
    Z facets(int base,I L,I tau,I iv,I c,I z,I tan)const{
        int i=2-base;
        std::vector<Vec> hull;hull.reserve(14);
        I S=s[1],thresh=X+tau;
        auto add=[&](I u,I v,I d){
            Vec node;
            node[i]=u;node[1]=v;node[base]=d;
            for(int k=0;k<3;k++){
                I y=low(s[k],high(0,node[k]));
                I term=1+(y-e)*(t[k]-y)/(e*t[k]);
                node[k]=high(0,high(term,y*(2*s[k]-y)/(e*t[k]))).l();
            }
            hull.push_back(node);
        };
        I stop=Q(3,10);
        add(stop,0,0);add(0,0,stop);
        auto shape=[&](I a0,I m0,I t0,bool lowcase){
            require(a0.lo>0 && a0.hi<D && m0.hi<D && m0.lo>-D);
            require((e+t0).lo>0 && (e-t0).lo>0);
            if(lowcase)add((e-a0*t0)/(1-a0),0,0);
            add(0,0,e);
            add(0,high(e,(e-a0*t0)/(1-a0*m0)),0);
            add((e+t0)/2,0,(e-t0)/2);
            if((t0-e*m0).hi>=0){
                I u=(t0-e*m0)/(1-m0);
                add(u,e-u,0);
            }
            if((t0-e*m0).lo<=0){
                I v=(e+t0)/(1+m0);
                add(0,v,e-v);
            }
        };
        I arg=sq(iv*tan*poly_asin(sq(z)/sq(S))/S);
        I H=1/root(1-arg),E=tan*(H-poly_asin(arg));
        I Mnew=(thresh+(base==0?E:-E))/H;
        I ct=c*H;
        require(Mnew.lo>0 && ct.hi<D);
        if(base==0){
            shape(ct,Mnew/S,Mnew-X,true);
        }else{
            require(X.lo>=0 && (e-X).lo>0);
            I slack=e+ct*Mnew-X;
            add(X+slack/(1-ct),0,0);
            add(X,slack,0);
            add(X+slack/2,0,slack/2);
            I rr=2*sq(iv)*thresh/(Q(22,7)*S);
            rr=(rr/root(1+sq(rr/iv))).l();
            require(rr.lo>0 && rr.hi<D);
            I b0=c*thresh/(rr*S);
            shape(b0,-rr,X-rr*S,false);
            I edge=e+c*thresh-X;
            add(X,edge/(1+b0*rr),0);
            add(X+edge/2,0,edge/2);
        }
        for(int j:{1,base})try{
            if(Z answer=support(i,j,L,hull))return answer;
        }catch(Reject){}
        return 0;
    }
    I hint=-2;
    Z rectangle(I L,I mu0,int steps){
        mu=mu0;
        I lower=L.l(),upper=L.h();
        require(lower.lo>=0 && lower.hi<upper.lo && upper.hi<=D);
        I m0=low(s[0],s[2])-Q(3,10);
        require((2*m0-s[1]).lo>0);
        I iv=root(1-sq(s[1])/(4*sq(m0)));
        I support0=-1000;
        for(size_t idx=0;idx<end.size();++idx){
            Vec w;
            for(int j=0;j<3;++j)w[j]=high(-R[idx][j]*cf[j],-Rmin[j]*cf[j]);
            I v=high(0,w[1]);
            I rest=high(mu.l()*w[0]+(1-mu.l())*v,mu.h()*w[0]+(1-mu.h())*v);
            for(I u:{lower,upper})support0=high(support0,sidebound[idx]+u*w[2]+(1-u)*rest);
        }
        I z=root(U-C/a*support0).l();
        I c=low(Q(2,5),2*z*iv/(Q(22,7)*s[1])*poly_asin(sq(z)/sq(s[1]))).l();
        require(c.lo>0);
        I zz=span(0,pp[1]);
        I bounds=span(mu.l()*pp[0]+(1-mu.l())*zz,mu.h()*pp[0]+(1-mu.h())*zz);
        I du0=span(lower*pp[2]+(1-lower)*bounds,upper*pp[2]+(1-upper)*bounds);
        I du=meet(span(umin,umax),C*(span(end.front(),end.back())-du0)/h);
        xspan=du;
        wide=mass(du).second;
        endpoints[0]=mass(xspan.l()).second;
        endpoints[1]=mass(xspan.h()).second;
        I f=-X.l()+Q(1,100000),g=Q(14,10)*e.h();
        I p=(lower+upper)/2,q=(mu.l()+mu.h())/2;
        I guess=sig==1?low(Q(107,1000),Q(42,1000)+Q(116,1000)*p)-Q(95,1000)*(1-p)*q:
          low(Q(70,1000),Q(32,1000)+Q(100,1000)*p)-Q(103,1000)*(1-p)*q;
        if(hint.lo>-D)guess=hint;
        for(int z0=0;z0<steps;++z0){
            I tau=high(f,low(g,guess)).l();
            hint=tau;
            I M0=X+tau;
            if(M0.lo<=0)return 0;
            auto check=[&](int k){
                for(int t0:{k==0?18:13,0,k==0?14:10}){
                    try{if(Z val=facets(k,L,tau,iv,c,z,Q(t0,100)))return val;}
                    catch(Reject){}
                }
                return Z(0);
            };
            Z highval=check(2);
            if(highval){
                Z lowval=check(0);
                if(lowval)return std::min(highval,lowval);
                g=tau;
            }else f=tau;
            if((g-f).hi<=100000000LL)return 0;
            guess=(f+g)/2;
        }
        return 0;
    }
    Z search(I l,I u,int depth,int maxdep){
        Z val=0;
        try{val=rectangle(l,u,depth<3?2:depth<5?4:7);}catch(Reject){}
        if(val)return val;
        I saved=hint;
        require(depth<maxdep);
        // Subdivide the two normalized charges, or the orientation interval.
        I width=(l.h()-l.l()),uw=(u.h()-u.l())*(1-l.l());
        I tw=(end.back()-end.front())*Q(1,64);
        if(width.lo>=uw.lo/10*7 && width.lo>=tw.hi){
            I p=((l.l()+l.h())/2).l();
            I lo=span(l.l(),p),hi=span(p,l.h());
            Z v=search(sig>0?hi:lo,u,depth+1,maxdep);
            hint=saved;
            return std::min(v,search(sig>0?lo:hi,u,depth+1,maxdep));
        }
        if(uw.lo/10*7>=tw.hi){
            I p=((u.l()+u.h())/2).l();
            I lo=span(u.l(),p),hi=span(p,u.h());
            Z v=search(l,sig>0?lo:hi,depth+1,maxdep);
            hint=saved;
            return std::min(v,search(l,sig>0?hi:lo,depth+1,maxdep));
        }
        I p=((end.front()+end.back())/2).l();
        Sign lo=*this,hi=*this;lo.split(-1000,p);hi.split(p,1000);
        Z a1=lo.search(l,u,depth+1,maxdep);
        Z a2=hi.search(l,u,depth+1,maxdep);

        return std::min(a1,a2);
    }
};
extern "C" Z verify_cell(const Z *data,const Z *par){
    try{
        Cell cell(data);
        I pre=I::box(par[0],par[1]);par+=2;
        I limit=I::at(*par++),cap=I::at(*par++);
        I lo=I::at(*par++),hi=I::at(*par++);
        require(lo.lo<=hi.hi);
        Z supplied=*par++;
        require(supplied>=0 && supplied<=24);
        int depth=static_cast<int>(supplied);
        Z best=100*D;
        for(int sig:{1,-1}){
            Sign ctx(cell,I::at(*par++),sig,cap,pre,limit);
            if(lo.lo>ctx.end.back().hi || hi.hi<ctx.end.front().lo)continue;
            if(lo.lo>ctx.end.front().lo || hi.hi<ctx.end.back().hi)ctx.split(lo,hi);
            best=std::min(best,ctx.search(span(0,1),span(0,1),0,depth));
        }
        return best;
    }catch(Reject){return 0;}
}
''',

}

if __name__ == '__main__':
    assert sys.argv[1:] in ([], ['--rates'])
    full = len(sys.argv) == 1
    reductions()
    listing(full)
    print('PASS' if full else 'PASS rates only (six angular placements omitted)', '1.8340')
