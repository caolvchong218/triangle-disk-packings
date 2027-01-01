"""Rational interval audit of the constants in chain.md.

Only Python's standard library is needed. This checks the strict numerical
inequalities, not the geometric hypotheses or the global case split.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import factorial

tests = []


def check(label, ok):
    if not ok:
        raise ArithmeticError(label)
    tests.append(label)


def atan_bounds(k):
    # Alternating series at 1/k. The sum of ten terms is a lower bound.
    l = sum(F((-1)**i, (2*i + 1)*k**(2*i + 1)) for i in range(10))
    return l, l + F(1, 21*k**21)


a, b = atan_bounds(5)
c, e = atan_bounds(239)
pl, ph = F("3.1415926"), F("3.1415927")
check("Machin bounds for pi", pl < 16*a - 4*e < 16*b - 4*c < ph)


@lru_cache(None)
def trig(degrees, odd):
    deg = F(degrees)
    x = deg * pl / 180
    # Degree-16 Taylor polynomial. The last term below bounds the change
    # when replacing the lower endpoint of pi by its true value.
    approx = sum((-1)**j * x**(2*j+odd) / factorial(2*j+odd)
                 for j in range(9-odd))
    error = abs(x)**17 / factorial(17) + abs(deg)*(ph-pl)/180
    return approx-error, approx+error


def sl(t):
    return trig(t, 1)[0]


def sh(t):
    return trig(t, 1)[1]


def cl(t):
    return trig(t, 0)[0]


def ch(t):
    return trig(t, 0)[1]


# The candidate d is the unique positive zero of
# 3 - 8 H d - 5 d^2 - 24 H d^3, decreasing in d and H for positive d.
Hl, Hh = F(".86602540"), F(".86602541")
dl, dh = F(".29417991"), F(".29417993")
ml, mh = Hl-2*dh, Hh-2*dl
Rh = F("1.26336")


def cubic(d, H):
    return 3 - 8*H*d - 5*d**2 - 24*H*d**3


check("H", 0 < Hl**2 < F(3, 4) < Hh**2)
check("d", cubic(dl, Hh) > 0 > cubic(dh, Hl))
check("radius", (dh+Hh)**2 + F(1, 4) < Rh**2)
check("reference bounds", F(".29417") < dl < dh < F(".29419")
      and F(".27764") < ml < mh < F(".27770") and Rh-Hl < F(".398"))
check("A below 19.4 degrees", dh*ch("19.4") < ml)
check("u below .098", dh**2-ml**2 < F(".098")**2)

# Core. Since the coefficient decreases with |beta|, check its right ends.
check("tangent at zero", F(".43") * (dh+Hh) < F(1, 2))
for t, bound in ((21, "0"), (12, ".212"), ("19.4", ".073")):
    check("coefficient at "+str(t), F(".43")*cl(t)-sh(t) > F(bound))
check("small tilt", dh-ml < F(".212")*F(".08"))
check("large tilt", dh*ch(12)-ml < F(".0102") < F(".073")*F(".14"))
check("v positive", ml - F(".14")*sh(21) > 0)
check("quadratic decrease", (1+F(".43")**2)*F(".14") < 2*F(".43")*dl)
check("upper tangent in (1)", ml > F("2.7")*F(".098"))

# Wing. All estimates use absolute values for the sign-sensitive terms.
check("central side endpoints", F(1, 2)-(dh-ml)/(2*Hl) > F(".489"))
check("q at least s", dh*sh("10.5") < F(".489")*cl("10.5"))
check("upper bound for |b+.5|", Rh**2-(Hl+ml)**2 < F(".54")**2)
check("weak x bound", ml*cl(21)**2 - (F("1.04")-F(".489")*cl(21))*sh(21) > F(".03"))
check("own-side wing y bound", F(".398")*sh(21)+F(".04") < F(".184"))
check("far core x", ml+Hl > F("1.14"))
check("far core y", Rh**2-F("1.14")**2 < F(".55")**2)
check("inner wing separator excluded", F("1.14")*cl(21)-F(".55")*sh(21) > F(".398"))
check("slope", 0 < sl(9) and sh(51) < F("1.24")*cl(51))
check("negative-angle alternative", F(".098")+F("1.24")*(F(".295")-F(".03")) < F(".489"))
check("positive wing D lower bound", cl(21)/2 - F(".398")*sh(21) > F(".324"))

# Cost in radians.
check("positive base point", sl(9) > F(".098"))
check("w coefficient", F(".2776")+cl(51) > F(".906"))
check("w estimate", F(".295")*sh(71) < F(".906")*F(".31"))
check("v1 estimate for negative a", F(".295")*sh(71) < F(".402")*F(".70"))
check("q estimate for negative a", F(".31")+F(".70")*sh(21) < F(".57"))

# The two wings and the monotone comparison.
check("wing x", Rh-cl(51) < F(".635"))
check("outer normal excluded", F(".27")/2 + Hl/2 > F(".398"))
check("B ordinate upper bound", Rh**2 - F(".906")**2 < F(".881")**2)
check("other normal excluded", -cl(21)*F(".906")+sh(21)*F(".881") < -F(".52"))
check("a_i cutoff", -F(".635")*sh(20)-F(".098")+cl(40) > F(".398"))
check("sine of half the discrepancy", 1-(41*ph/360)**2/6 > F(".97"))
check("ratio comparison", sl("9.5") > F(".47")*sh(20))
check("strict sine gain", F(".97")*F(".47") > F(".4") > F(".31"))
# On [110,159] we have sin T >= sin 159, 0 < -cos T <= -cos 159.
check("Psi derivative is decreasing", sl(159) + dh*cl(159) > 0)
check("Psi derivative cutoff", ch(110)-dl*sl(110) < -F(".61") < -F(".57"))
check("gamma above 13 degrees", sl(17) > dh*ch(17))
check("gamma below 19.4 degrees", sh("10.6") < dl*cl("10.6"))

# Top group.
check("cap-case displacement", 1-(21*ph/180)**2/6 > F(".31"))
check("top own-side ordinate", F(".398")*sh(21) < F(".143"))
check("own-side displacement", F(".489")-F(".143") > F(".31"))
print(f"All {len(tests)} strict numerical checks passed.")
