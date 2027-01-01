"""Exact checks for the arrangement in explicit.md.

Run with python -IB explicit_check.py. No third-party modules or input files.
"""
from fractions import Fraction as F
from itertools import combinations
from math import isqrt


def check(condition, label):
    if not condition:
        raise ValueError(label)


# x^3 = (4-8x-5x^2)/18.  H^2 = 3/4. The cubic has no rational root:
# its reduction modulo 13 has no root. H therefore supplies a quadratic
# extension. Each element has six rational coefficients.
def cubic(t):
    return 18*t**3 + 5*t**2 + 8*t - 4


check(all(cubic(j) % 13 for j in range(13)), "cubic reduction")
check(all((432*j**3-853*j**2+536*j-439) % 13 for j in range(13)), "radius cubic")
check(isqrt(439 * 432)**2 != 439 * 432, "nonsquare norm")
xl = F("0.33968971066574272160564192846750712465495769469171182257246")
hl = F("0.86602540378443864676372317075293618347140262690519031402790")
xh, hh = xl + F(1, 10**59), hl + F(1, 10**59)
check(0 < xl < xh and cubic(xl) < 0 < cubic(xh), "bounds on x")
check(0 < hl < hh and hl*hl < F(3, 4) < hh*hh, "bounds on H")
LO = (F(1), xl, xl**2, hl, hl*xl, hl*xl**2)
HI = (F(1), xh, xh**2, hh, hh*xh, hh*xh**2)


class Field:
    def __init__(self, a):
        if isinstance(a, Field):
            self.a = a.a
        elif isinstance(a, (tuple, list)):
            self.a = tuple(map(F, a))
        else:
            self.a = (F(a),) + (F(0),)*5

    def __eq__(self, other):
        return self.a == Field(other).a

    def __neg__(self):
        return Field([-v for v in self.a])

    def __add__(self, other):
        return Field([a+b for a, b in zip(self.a, Field(other).a)])

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-Field(other))

    def __rsub__(self, other):
        return Field(other) - self

    def __mul__(self, other):
        out = [[F(0)]*5 for _ in range(2)]
        for i, a in enumerate(self.a):
            if not a:
                continue
            for j, b in enumerate(Field(other).a):
                if not b:
                    continue
                h = i//3 + j//3
                out[h % 2][i % 3 + j % 3] += a*b*(F(3, 4) if h == 2 else 1)
        for row in out:
            for k in (4, 3):
                for offset, coeff in enumerate((4, -8, -5)):
                    row[k-3+offset] += row[k]*coeff/18
        return Field(out[0][:3] + out[1][:3])

    __rmul__ = __mul__

    def __truediv__(self, other):
        # Solve the six rational coefficient equations for other * z = self.
        other = Field(other)
        cols = [(other * b).a for b in BASIS]
        m = [list(row) + [rhs] for row, rhs in zip(zip(*cols), self.a)]
        for k in range(6):
            p = next(i for i in range(k, 6) if m[i][k])
            m[k], m[p] = m[p], m[k]
            m[k] = [v / m[k][k] for v in m[k]]
            for i in range(6):
                if i != k and m[i][k]:
                    m[i] = [a-m[i][k]*b for a, b in zip(m[i], m[k])]
        result = Field([row[6] for row in m])
        check(other * result == self, "field division")
        return result

    def sign(self):
        if not any(self.a):
            return 0
        low = sum(a*(l if a >= 0 else h) for a, l, h in zip(self.a, LO, HI))
        high = sum(a*(h if a >= 0 else l) for a, l, h in zip(self.a, LO, HI))
        if low > 0:
            return 1
        if high < 0:
            return -1
        raise ArithmeticError("increase interval precision")


BASIS = [Field([int(j == i) for i in range(6)]) for j in range(6)]
one, x, _, H, d, _ = BASIS
zero = Field(0)
half = F(1, 2)
b = H + d
L = d*(2*H+d)/(H-d)
R2 = b*b + F(1, 4)
check(L*L == 1 + d*d and L.sign() > 0, "equation (1)")
check(R2*(R2*(432*R2-853)+536) == 439, "sextic")
check(x*(36*R2+69) == 62*R2-56, "rational inverse")
rlo = F("1.263359169297372094628653310598264928719169833701")
rhi = rlo + F(1, 10**48)
check((R2-rlo*rlo).sign() > 0 and (R2-rhi*rhi).sign() < 0, "radius digits")


def add(a, b):
    return (a[0]+b[0], a[1]+b[1])


def mul(r, a):
    return r*a[0], r*a[1]


def sub(a, b):
    return add(a, mul(-1, b))


def dot(a, b):
    return a[0]*b[0]+a[1]*b[1]


def J(a):
    return -a[1], a[0]


def flip(a):
    return -a[0], a[1]


def norm2(a):
    return dot(a, a)


P, M, T, E, A = (zero, d), (Field(half), d), (Field(half), b), (one, d), (zero, d-H)
n = one/L, -d/L
e = J(n)
Q = mul(d, n)
Bm, Bp = sub(mul(b, n), mul(half, e)), add(mul(b, n), mul(half, e))
D = sub(Q, e)
m = H, Field(-half)
check(D == (zero, -L), "common bottom vertex")
check(dot(m, Q) == (H-d)*half and dot(m, Q).sign() > 0, "central contact")
tri = {
    1: (Q, Bm, D), 2: (flip(Q), flip(Bm), D),
    3: (flip(Q), flip(Bm), flip(Bp)), 4: (Q, Bm, Bp),
    5: (A, M, flip(M)), 6: (P, T, flip(T)),
    7: (P, T, E), 8: (P, flip(T), flip(E)),
}


def sides(owner, target):
    for j in range(3):
        a, p, q = owner[j], owner[(j+1) % 3], owner[(j+2) % 3]
        normal = J(sub(p, a))
        orient = dot(normal, sub(q, a)).sign()
        check(orient != 0, "nondegenerate")
        yield max(dot(normal, sub(v, a)).sign()*orient for v in target)


walls = {}
for i, points in tri.items():
    for a, p in combinations(points, 2):
        check(norm2(sub(p, a)) == 1, "edge length")
    slack = [(R2-norm2(p)).sign() for p in points]
    check(min(slack) >= 0, "disk")
    walls[i] = slack.count(0)
check(list(walls.values()) == [1, 1, 2, 2, 0, 2, 1, 1], "wall incidences")
contacts = set()
for i, j in combinations(tri, 2):
    s1, s2 = list(sides(tri[i], tri[j])), list(sides(tri[j], tri[i]))
    sep = min(s1+s2)
    check(sep <= 0, f"overlap {i},{j}")
    if sep == 0:
        contacts.add(10*i+j)
    if (i, j) == (1, 2):
        check(s1 == [1, 1, 0] and s2 == [1, 1, 0], "two choices at D")
check(contacts == {14, 23, 67, 68, 57, 58, 12, 15, 25, 35, 45, 56, 78}, "contact graph")
print("Exact witness: 24 edges, 24 vertices, 28 separating-axis checks, 13 touching pairs.")
