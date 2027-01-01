"""Exact certificates for packed faces of the triangular lattice.

Run "python lattice.py" to verify with the standard library.  Use
"--search" for the optional NumPy refinement, "--check-full" for a second
direct check, or "--emit N" to print all face indices as CSV to stdout.
"""
from argparse import ArgumentParser
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt, pi, sqrt

# Rows: (A,B,D) for center (A e1 + B e2)/D, squared radius numerator
# and denominator, number strictly inside, number at most the radius.
CASES = {
    1001: ((17,17,60), 177289, 1200, 993, 1001),
    2027: ((190,128,571), 95732437, 326041, 2021, 2027),
    10000: ((257,104,1593), 1193526061, 845883, 9994, 10000),
}


def norm(x, y):
    return x*x + x*y + y*y


def faces(m):
    """Each record has the indices i,j,kind and its three lattice points."""
    for i in range(-m, m + 1):
        for j in range(-m, m + 1):
            a, b = (i+1, j), (i, j+1)
            yield (i,j,0), ((i,j),a,b)
            yield (i,j,1), ((i+1,j+1),a,b)


def value(face, A, B, D):
    return max(norm(D*i-A, D*j-B) for i,j in face)


def ceiling(a,b):
    return -((-a)//b)


def intervals(center,T):
    """Inclusive runs of base indices of full faces in each horizontal strip."""
    A,B,D = center
    if T < 0:
        return
    limit = isqrt(4*T//3)
    # At row j we need (2*D*i-2*A+y)^2 <= 4*T-3*y^2.
    last = None
    for j in range(ceiling(B-limit,D), (B+limit)//D+1):
        y = D*j-B
        width = isqrt(4*T-3*y*y)
        L,U = ceiling(2*A-y-width,2*D), (2*A-y+width)//(2*D)
        if last is not None:
            l,u = last
            for kind,lo,hi in ((0,max(l,L),min(u-1,U)),
                               (1,max(l-1,L),min(u-1,U-1))):
                if lo <= hi:
                    yield j-1,kind,lo,hi
        last = (L,U)


def verify(n, emit=False):
    center,p,q,inside,total = CASES[n]
    A,B,D = center
    if D <= 0 or q <= 0 or p <= 0 or p*D*D % q:
        raise ValueError("invalid radius denominator")
    T = p*D*D//q
    def count(t):
        return sum(hi-lo+1 for _,_,lo,hi in intervals(center,t))
    if not (count(T-1) == inside < n == total == count(T)):
        raise ValueError(f"face count mismatch for n={n}")
    if emit:
        print("i,j,kind")
        for j,kind,lo,hi in intervals(center,T):
            for i in range(lo,hi+1):
                print(i,j,kind,sep=",")
    else:
        print(f"Verified n={n} at center {center}, R^2={p}/{q}, "
              f"R={sqrt(p/q):.12f}, strict={inside}, closed={total}")


def report(n, center):
    """Sort all possible faces in the finite window using only integers."""
    A, B, D = center
    assert D > 0 and 0 <= B <= A and 2*A+B <= D
    m = 2*isqrt(n)+6
    order = sorted((value(tri,A,B,D), idx) for idx,tri in faces(m))
    threshold = order[n-1][0]
    # An omitted face has a vertex with at least one index outside [-m,m].
    # norm(x,y) >= 3/4 max(x*x,y*y), and 0 <= A/D,B/D <= 1.
    assert 4*threshold < 3*(m*D)**2
    square = Fraction(threshold, D*D)
    inside = sum(v < threshold for v,_ in order)
    count = sum(v <= threshold for v,_ in order)
    assert inside < n <= count
    result = (center, square.numerator, square.denominator, inside, count)
    print(f"{n}: {result}, R = {sqrt(square):.12f}, "
          f"area lower bound = {sqrt(n*sqrt(3)/(4*pi)):.12f}",flush=True)
    return result


def circumcenters(points):
    """Lattice coordinates of midpoint and circumcenter candidates."""
    def reduce3(A, B, D):
        f = gcd(A, B, D) * (1 if D > 0 else -1)
        return A//f, B//f, D//f

    def eq(p, q):
        x, y = p[0]-q[0], p[1]-q[1]
        return 2*x+y, 2*y+x, norm(*p)-norm(*q)

    for p,q in combinations(points, 2):
        yield reduce3(p[0]+q[0],p[1]+q[1],2)
    for p,q,r in combinations(points, 3):
        x,y,z = eq(p,q)
        u,v,w = eq(p,r)
        if x*v != y*u:
            yield reduce3(z*v-y*w,x*w-z*u,x*v-y*u)


def search(n, rounds=15):
    """Search only a window of active faces around the origin's n-th radius.

    The search tries to improve upper bounds. The verification performed
    by report() is independent of the search and its pruning.
    """
    import numpy as np
    m = 2*isqrt(n)+6
    initial = [(value(t,0,0,1),t) for _,t in faces(m)]
    r0 = sqrt(sorted(v for v,_ in initial)[n-1])
    # In the symmetry triangle every center moves less than 0.58 from O.
    # Each face radius, and hence also its n-th order statistic, changes
    # by <0.58. Discard only faces more than 1.2 away from the cutoff.
    below = sum(v < (r0-1.2)**2 for v,_ in initial)
    active = [t for v,t in initial if (r0-1.2)**2 <= v <= (r0+1.2)**2]
    pts = sorted({p for t in active for p in t})
    mapping = {p:i for i,p in enumerate(pts)}
    idx = np.array([[mapping[p] for p in t] for t in active],dtype=np.intp).T
    X,Y = np.array(pts,dtype=np.int64).T
    rank = n-below-1

    def batch(pairs, D):
        assert (D*(2*m+3))**2*3 < 2**63
        A,B = pairs.T
        x,y = D*X - A[:,None], D*Y - B[:,None]
        w = norm(x,y)
        scores = np.maximum(np.maximum(w[:,idx[0]],w[:,idx[1]]),w[:,idx[2]])
        scores.partition(rank,axis=1)
        return scores[:,rank].copy()

    D = 96
    pairs = np.array([(i,j) for i in range(D//2+1)
                      for j in range(min(i,D-2*i)+1)],dtype=np.int64)
    for depth in range(rounds+1):
        scores = np.concatenate([batch(pairs[k:k+256], D)
                                 for k in range(0,len(pairs),256)])
        winner = int(scores.argmin())
        best = int(scores[winner])
        if depth == rounds:
            break
        # Rounding a center down in both coordinates moves it by <2/D.
        # Expand only mesh squares whose corners are within that margin.
        near = pairs[scores <= (isqrt(best)+3)**2]
        pairs = np.vstack([2*near + (i,j) for i in (0,1) for j in (0,1)])
        D *= 2
        A,B = pairs.T
        pairs = pairs[(B<=A)&(2*A+B<=D)]
    A,B = map(int,pairs[winner])
    base = isqrt(best)
    close = [p for p in pts if abs(isqrt(norm(D*p[0]-A,D*p[1]-B))-base) <= 20]
    candidates = {(A,B,D)}
    for a,b,d in circumcenters(close):
        if 0 <= b <= a and 2*a+b <= d and norm(a*D-A*d,b*D-B*d) <= (30*d)**2:
            candidates.add((a,b,d))
    def objective(c):
        cutoff = sorted(value(t,*c) for t in active)[rank]
        return Fraction(cutoff,c[2]**2), c[2], c
    best_center = min(candidates,key=objective)
    print(f"Mesh denominator {D}, last layer {len(pairs)} points, "
          f"{len(close)} near-boundary vertices, {len(candidates)} candidates")
    return report(n,best_center)


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--search",action="store_true")
    ap.add_argument("--check-full",action="store_true")
    ap.add_argument("--emit",type=int,metavar="N")
    args = ap.parse_args()
    if args.search:
        for n in (1001,2027,10000):
            search(n)
    elif args.emit is not None:
        if args.emit not in CASES:
            ap.error("unknown N")
        verify(args.emit, True)
    else:
        for n,row in CASES.items():
            verify(n)
            if args.check_full and report(n,row[0]) != row:
                raise ValueError(f"direct check failed for n={n}")


if __name__ == "__main__":
    main()
