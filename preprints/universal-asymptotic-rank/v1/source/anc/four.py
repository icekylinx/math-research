"""Four-site comparison with one fixed projection per region."""
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt

# Order, coordinate for the cut, side, fourth expression, weights,
# signed offsets (numerators and denominator), number of vertices.
cases = [
    (2, 0,  1, 'none', (4,6,7,0), (-2,5,-2), 21, 4),
    (2, 0, -1, 'minus',(1,5,6,2), (0,1,-1),   4, 4),
    (2, 0, -1, 'plus', (0,4,5,3), (0,1,0),    4, 4),
    (3, 1,  1, 'none', (1,2,2,0), (0,-1,1),   4, 5),
    (3, 1, -1, 'seven',(2,1,5,2), (-1,-1,1),  4, 4)]


def vertices(caps, axis, side):
    # The inequalities are a*x + b*y <= c, with x=z_1 and y=z_2.
    planes = [(-1,0,0),(0,-1,0),(1,1,1),(1,0,caps[0]),(0,1,caps[1]),
              (-1,-1,caps[2]-1),(-1,-2,-1)]
    if axis == 0:
        planes.extend([(-1,1,0),(side,0,Q(5*side,8))])
    else:
        planes.append((0,side,Q(7*side,10)))
    out = set()
    for (a,b,c),(d,e,f) in combinations(planes,2):
        det = a*e-b*d
        if det:
            x,y = Q(c*e-b*f,det), Q(a*f-c*d,det)
            if all(g*x+h*y<=k for g,h,k in planes):
                out.add((x,y,1-x-y))
    return out


def root(t):
    return Q(isqrt(int(t*10**12)),10**6)


def check(m,axis,side,name,weights,offsets,den,count):
    I = range(3)
    tau = Q(96825,10**5) if m == 2 else Q(72,73)
    assert m != 2 or tau*tau > Q(15,16)
    n = (m-1,1,1)
    caps = [1-Q(2*j-1,2*m) for j in n]
    points = vertices(caps,axis,side)
    assert len(points) == count
    w = [Q(j,sum(weights)) for j in weights]
    d = [Q(j,den) for j in offsets]
    margins = []
    for z in points:
        p = [1-z[i]/n[i] for i in I]
        t = [m*(caps[i]-z[i])/(n[i-1]*n[i-2])-1 for i in I]
        # Lower bounds for the components of the light-edge projections.
        u,v = [],[]
        for b,c in zip(t,d):
            base = root((1+b)*(1-c*c)/2)
            offset = c*root((1-b)/2)
            error = abs(c)*Q(1,10**6)
            u.append(base+offset-error)
            v.append(base-offset-error)
        # Coordinates of the extra expression in q1,q2,q3,R,r1,r2,r3.
        extra = {'minus': (1,0,0,p[2],t[1],Q(3,4),Q(13,8)),
                 'plus':  (0,1,1,0,0,Q(1,4),Q(1,2)),
                 'seven': (1,0,1,0,tau/3,0,tau/6)}.get(name,(0,)*7)
        B = [sum(w[:3])-w[i]+w[3]*extra[i] for i in I]
        assert min(B)>0
        H = [max(p[i], (2*tau*n[i]/m-w[3]*extra[4+i]
             -w[(i-1)%3]*u[i-1]-w[(i-2)%3]*v[i-2])/B[i]) for i in I]
        assert max(H)<=1
        value = w[3]*extra[3]+sum(B[i]*(p[i]*H[i]+root((1-p[i]**2)*(1-H[i]**2))) for i in I)
        margins.append(value-2*tau)
    assert min(margins)>Q(1,20000)
    print(2*m+1, name, count, "vertices, scaled margin", int(min(margins)*10**6))


if __name__ == "__main__":
    for row in cases:
        check(*row)
