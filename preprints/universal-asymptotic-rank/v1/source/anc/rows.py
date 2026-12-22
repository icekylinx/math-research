"""The five-entry estimate in Appendix A, using exact square-root bounds."""
from fractions import Fraction as Q
from math import isqrt


def root(x):
    return Q(isqrt(int(x * 10**16)), 10**8)


a2 = Q(15, 64)
p = Q(4, 7) - a2


def f(t):
    # The coefficient of a is negative, so use the upper endpoint.
    return 1 + root(t-a2) + root(Q(3, 2)-t) - Q(21, 4)*(root(a2)+Q(1, 10**8))


assert f(Q(4, 7)) > 0 and f(Q(5, 8)) > 0
assert f(Q(1, 2)) + Q(7, 5)*f(Q(5, 8)) > 0
assert root(13*(1-p)/14) - root(p/14) - Q(1, 10**8) > Q(5, 8)
assert 1 - 2*p + Q(4, 5)*root(p*(1-p)) > Q(7, 10)
print("Five-entry row bounds passed.")
