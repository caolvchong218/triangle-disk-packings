"""Exact interval check for the wing estimates in gap-groups.md.

Run from the project root with python -B papers/eight/gap_groups.py.
Only the standard library and the adjoining gap.py are required.
"""
from functools import cache
from math import isqrt

from gap import B, HALF, R, H0, H1, require, f, trig, prodmax, absmin

S0 = 277_500_000
W0 = 489_000_000
U0, U1 = 1_047_196_666, 1_047_200_000  # enclosing pi/3
AMAX = 367_000_000
K0, K1, T1 = 270_000_000, 398_000_000, 550_000_000
M, m = 836_000_000, 558_000_000
require(3*U0 <= 3_141_590_000 and 3*U1 >= 3_141_600_000)
require(AMAX*60 > 21*U1)
require((H0//3+K0) > T1)
require(5 * AMAX**2 < B**2)  # cos(alpha) >= 1-alpha^2/2 > 0.9
require(K1 > R-H0)


def minprod(a, b, c, d):
    return -prodmax(a, b, -d, -c)


@cache
def frame(alo, ahi, tlo, thi):
    # alpha in [alo,ahi], t in [tlo,thi]. No interval straddles t=0.
    c, C, s, T = trig(alo, ahi)
    c, C = max(c, 900_000_000), min(C, B)
    # cos(alpha) >= 1-alpha^2/2 > 0.9
    sn = absmin(s, T)
    # Lower bound for k from the cap or from the wing's inner side.
    h = S0*B + HALF*sn + minprod(tlo, thi, s, T)
    cap = h // (C if h >= 0 else c)
    side = (S0*c + W0*sn) // B
    lo = min(cap, side)
    hi = isqrt(R**2 - absmin(tlo, thi)**2) + 1 - H0
    if lo > hi:
        return None
    return lo, hi


def wing_angle(alo, ahi, tlo, thi, lo, hi):
    # Returns an enclosure of |omega| under the asserted sign, so a negative
    # lower bound indicates the sign still needs to be checked.
    if thi <= 0 and tlo < 0:
        return wing_angle(-ahi, -alo, -thi, -tlo, lo, hi)
    require(tlo >= 0)
    # H*r0 = 1/4
    z0 = tlo//2 - (H1*hi)//B - 1 - B//4
    z1 = (thi+1)//2 - (H0*lo)//B - B//4
    return alo + U0 + f(z0), ahi + U1 + f(z1) + 1


def split(box):
    k = max(range(0, len(box), 2), key=lambda i: box[i+1]-box[i])
    a, b = box[k:k+2]
    mid = (a+b)//2
    if a == mid:
        raise ArithmeticError(("unresolved", box))
    return [box[:k] + J + box[k+2:] for J in ((a, mid), (mid, b))]


def single():
    stack = [(-AMAX, AMAX, 0, R)]
    excluded = proved = 0
    while stack:
        X = stack.pop()
        bound = frame(*X)
        if bound is None:
            excluded += 1
            continue
        lo, hi = bound
        if lo > K0 and X[3] < T1:
            low, high = wing_angle(*X, lo, hi)
            if low > 0 and high < M:
                proved += 1
                continue
        stack.extend(split(X))
    print("One wing. Exclusions, successes:", excluded, proved)


def pair():
    Z = [(-AMAX, AMAX, -T1, 0), (-AMAX, AMAX, 0, T1)]
    stack = [x+y for x in Z for y in Z]
    excluded = separated = proved = 0
    while stack:
        box = stack.pop()
        X, Y = box[:4], box[4:]
        A, Bnd = frame(*X), frame(*Y)
        if A is None or Bnd is None:
            excluded += 1
            continue
        # A positive-side separator on i has level
        # (k_i+H)/2 + H*t_i = k_i/2 + H*(1/2+t_i).
        S = A[0]*HALF + minprod(H0, H1, HALF+X[2], HALF+X[3])
        c, C, s, T = trig(U0+X[0]-Y[1], U1+X[1]-Y[0])
        F = prodmax(*Bnd, c, C) + prodmax(Y[2]-HALF, Y[3]-HALF, s, T)
        if S > F:
            separated += 1
            continue
        if X[3] < 0 and Y[2] > 0 and A[0] > K0 and Bnd[0] > K0:
            if wing_angle(*X, *A)[0] > m and wing_angle(*Y, *Bnd)[0] > m:
                proved += 1
                continue
        stack.extend(split(box))
    print("Two wings. Exclusions, failed projections, successes:", excluded, separated, proved)


if __name__ == "__main__":
    single()
    pair()
