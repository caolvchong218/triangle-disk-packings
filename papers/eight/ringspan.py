"""Exact integer enclosure of both outside angular excursions, see ringspan.md.

Uses the local companion gap.py and the Python standard library.
All angular variables are in radians, in units of 1/S.
"""
from math import isqrt, factorial
from functools import cache

S = 10**9
H0,H1 = 866025403,866025404
R = 1263400000
C = 398000000
Z = 595000000
G = 793000000
J = S//1000
DZ = J
DN = 2*J
DU = 3*J


def check(flag):
    if not flag:
        raise ArithmeticError("unverified bound")


check(4*H0**2 < 3*S*S < 4*H1**2)
check(H1*R < S*(S//2+Z) and R-H0 < C)
check(H0-2*C > 70*J)
check(3**31*S < factorial(31))
den = [factorial(i)*S**(i-1) for i in range(1,31)]


def trig(lo,hi):
    """Taylor at the midpoint, then add one Lipschitz radius."""
    check(-3*S <= lo <= hi <= 3*S)
    mid = (lo+hi)//2
    p = 1
    c,s = S,0
    for i,d in enumerate(den,1):
        p *= mid
        t = (p if i%4<2 else -p)//d
        if i%2:
            s += t
        else:
            c += t
    err = hi-mid+17
    return c-err,c+err,s-err,s+err


def corr(z):
    return z*(86*S*S+40*abs(z)*S+40*z*z)//(100*S*S)


def caps():
    # For each integer b, bound omega from above for pieces in x >= b/1000.
    # An empty cell stays negative. All products K below have scale S^2.
    U = [-10*S]*399
    frames = []
    for z in range(-Z,Z,DZ):
        w = S//2+max(z,-z-DZ,0)
        l = max(C,w*S//(2*H1))
        L = isqrt(R**2-w**2)+1
        frames.append((z,z+DZ,l,L,corr(z+DZ)+1))
    check(2620*J*6*7 > 5*22*S)
    for n in range(-2620*J,2620*J,DN):
        c,C1,s,T = trig(n,n+DN)
        floor = max(min(H0*c,H1*c), (S//2)*max(s,-T,0))
        upper = n+DN
        for z,Z1,l,L,f in frames:
            K = (L if C1>=0 else l)*C1-min(z*s,z*T,Z1*s,Z1*T)-floor
            if K < 70*J*S:
                continue
            ix = min(398,K//(S*J))
            U[ix] = max(U[ix],upper+f)
    for i in reversed(range(70,398)):
        U[i] = max(U[i],U[i+1])
    print("Cap upper bound at .070:",U[70],flush=True)
    check(U[70] <= 1240*J)
    return U


def verify():
    # Include the initial exclusion. If all eight largest side levels
    # were >= C, the eight angular gaps would sum to more than 2*pi.
    import gap
    check((gap.B,gap.H0,gap.H1,gap.R,gap.L0,gap.Z,gap.G)==(S,H0,H1,R,C,Z,G))
    check(8*G*7 > 44*S)
    check(2*(3*C-H0) < H0)  # norm of a center with ell<C is <H/3.
    gap.verify()
    print("Verified exclusion of a central largest side level >= .398.")
    U = caps()
    # Precompute the lower endpoints of the deviation bins in [0,pi/3].
    # A lower bound on k has scale S^2. Here si is a lower bound on
    # sin(u)/sqrt(3), with scale S.
    angles = []
    for u in range(0,1048*J,DU):
        co,_,sn,_ = trig(u,u)
        angles.append((u+DU,co,max(0,sn)*S//(2*H1)))
    check(1048*J*3*7 > 22*S)
    # Global span obtained from two 120-degree adjacent central sides.
    @cache
    def excursion(a,b):
        result = 200*J
        for end,co,si in angles:
            ix = max(b,(b*co+(2*a+b)*si)//S)
            if ix < 398:
                result = max(result,end+U[ix])
        return result
    # Once all central levels are at least .277, both ends of any group
    # can be bounded at the same lower bins. Use monotonicity of U.
    near = excursion(277,277)
    print("One excursion with all levels >= .277:",near)
    check(2*near+2096*J < 5*G)
    largest = -1
    count = 0
    for b in range(70,398):
        for c in range(b,398):
            # A,B,C denote actual side levels; a,b,c are integer lower bins.
            # b and c enclose the two smaller levels, in increasing order.
            a = max(c,H0//J-b-c-2)
            if a >= 398 or (a+b+c)*J > H1:
                continue
            w = excursion(a,b)+excursion(a,c)
            count += 1
            if w > largest:
                largest = w
                witness = (a,b,c)
    check(count > 0)
    print("Pairs of bins, largest sum, maximizing bins:",count,largest,witness)
    print("Enlarged span bound, 5G:",largest+2096*J,5*G)
    check(2096*J*3*7 > 2*22*S)
    check(largest+2096*J < 5*G)
    print("Verified that the two smaller groups together have at most five pieces.")


if __name__ == "__main__":
    verify()
