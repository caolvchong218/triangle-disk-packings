"""Exact interval check for the central-triangle lemma in gap.md.

Python 3.10+, standard library only. All bounds are integers in units 1/B.
No files are read or written. Run with python gap.py.
"""
from functools import cache
from math import factorial, isqrt

B = 10**9
HALF = B // 2
R = 1_263_400_000
H0, H1 = 866_025_403, 866_025_404
L0 = 398_000_000
Z = 595_000_000
D0, D1 = -500_000_000, 4_500_000_000
A0, A1 = 1_300_000_000, 2_889_000_000
G = 793_000_000


def require(ok):
    if not ok:
        raise ArithmeticError("Invalid enclosure")


require(4 * H0**2 < 3 * B**2 < 4 * H1**2)
require(R - H0 < L0 and H1 * R < (Z + HALF) * B)
require(2 * 314 * B > 3 * 100 * (A0+G) and 2 * 22 * B < 3 * 7 * (A1-G))


def f(z):
    """Round the odd increasing angle correction down, in radians."""
    return z * (86 * B**2 + 40 * abs(z) * B + 40 * z**2) // (100 * B**2)


require(D0 <= A0 - 2 * (f(Z) + 1) and D1 >= A1 + 2 * (f(Z) + 1))


def absmin(a, b):
    return max(a, -b, 0)


def prodmax(a, b, c, d):
    return max(a*c, a*d, b*c, b*d)


@cache
def frame(a, b):
    """Bounds on f, ell and the support of the +120 degree side for z in [a,b]."""
    v = HALF + absmin(a, b)
    L = max(L0, v * B // (2 * H1))
    U = isqrt(R**2 - v**2) + 1
    m = HALF + a
    # The width bound also gives support >= H-R. Keep support in units 1/B^2.
    low = max((H0 - R)*B, min(m*H0, m*H1) - HALF*U)
    return f(a), f(b)+1, L, U, low


# Taylor polynomials of degree 30, with exact floor division term by term.
# The remainder for either function on |D| <= 9/2 is below 1/B.
require(9**31 * B < 2**31 * factorial(31))
DEN = [factorial(k) * B**(k-1) for k in range(1, 31)]


@cache
def trig(a, b):
    m = (a + b) // 2
    # Both functions are 1-Lipschitz. At most 15 terms lose <1 unit each.
    err = b - m + 17
    sine, cosine = 0, B
    power = 1
    for k, denom in enumerate(DEN, 1):
        power *= m
        term = (power if k % 4 < 2 else -power) // denom
        if k % 2:
            sine += term
        else:
            cosine += term
    return cosine-err, cosine+err, sine-err, sine+err


def verify():
    # x = z_i, y = z_j, D = 120 degrees - (N_j - N_i), all in fixed point.
    stack = [((-Z, Z), (-Z, Z), (D0, D1))]
    counts = [0, 0, 0]
    while stack:
        box = stack.pop()
        X, Y, D = box
        p0, p1, _, _, S = frame(*X)
        q0, q1, L, U, _ = frame(*Y)
        if D[0]+p0-q1 > A1 or D[1]+p1-q0 < A0:
            counts[0] += 1
            continue
        c, C, s, T = trig(*D)
        ys = prodmax(*Y, s, T)
        edge = prodmax(L, U, c, C) + ys - HALF * absmin(s, T)
        apex = prodmax(L-H1, U-H0, c, C) + ys
        if min(edge, apex) < S:
            counts[1] += 1
            continue
        # Bisect the longest coordinate. Both halves are closed.
        k = max(range(3), key=lambda i: box[i][1]-box[i][0])
        a, b = box[k]
        m = (a+b) // 2
        if a == m:
            raise ArithmeticError(("unresolved", box))
        for J in ((a, m), (m, b)):
            stack.append(box[:k] + (J,) + box[k+1:])
        counts[2] += 1
    require(counts[0]+counts[1] == counts[2]+1)
    print("Verified. Angle exclusions, projection exclusions, splits:", *counts)


if __name__ == "__main__":
    verify()
