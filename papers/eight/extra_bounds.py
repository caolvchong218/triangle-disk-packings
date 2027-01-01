"""Exact scalar checks for ringmax.md and gap-groups.md.

Run with python -IB extra_bounds.py. No data files or project imports.
The separate exhaustive angle and projection checks remain in gap.py and
gap_groups.py. This file verifies the hand estimates in the two notes.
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


check("decimal bounds on pi", F("3.14159") < pl < ph < F("3.14160"))
pi_checks = len(tests)


def rad_hi(deg):
    return F(deg)*ph/180


def rad_lo(deg):
    return F(deg)*pl/180


# ringmax.md: r is the reference radius and b = H+d = sqrt(r^2-1/4).
# The upper bounds on b, d also hold for every smaller feasible radius.
rl, rh = F("1.26335"), F("1.2634")
Hl, Hh = F(".86602540"), F(".86602541")
bl, bh = F("1.16019"), F("1.16026")
dl, dh = bl-Hh, bh-Hl
half = F(1, 2)
check("H squared", 0 < Hl**2 < F(3, 4) < Hh**2)
check("H range", F(".86602") < Hl < Hh < F(".86603"))
check("b squared", 0 < bl**2 < rl**2 - half**2 < rh**2 - half**2 < bh**2)
check("b range", F("1.1601") < bl < bh < F("1.1603"))
check("d range", F(".2941") < dl < dh < F(".2943") < F(".295"))
check("1 - sqrt(3)d", 1-2*Hh*dh > F(".490") > F(".486"))
check("container and width", rh < F("1.264") and rh-Hl < F(".398"))

# Explicit trigonometric cutoffs of the numerical margins paragraph.
check("cos 8", cl(8) > F(".9902"))
check("sin 8", sl(8) > F(".1391"))
check("cos 14", cl(14) > F(".9702"))
check("sin 14", sl(14) > F(".2418"))
check("tan 4", 0 < sh(4) < F(".070")*cl(4))
check("tan 7", 0 < sh(7) < F(".123")*cl(7))
check("sin 16", sh(16) < F(".276"))
check("alpha in (23,24)", sh(23) < F(".391") < F(".395") < half/rh
      < half/rl < F(".397") < F(".406") < sl(24))
check("cot 36", sl(36) > F(".58") and ch(36) < F(".82")
      and F(".82") < F("1.60")*F(".58"))

# Cap branch: the set [23,60] with |30 - tau|>14 lies above 44.
check("cap boundary", rh-dl < F(".9702") < cl(14))
check("cap angle ranges", 30-14 < 23 and 30+14 == 44 and 60-44 == 16)
check("slope at H+d", 2*bl > F("2.32"))
check("bracketing for cap pieces", ch(44) < 2*Hl*sl(44))

# Own-side branch. For 0 <= u <= 14 the coefficient of a in (2)
# is positive. The indicated derivative of the expression with d is positive.
check("support coefficient", cl(14)-2*Hh*sh(14) > 0)
check("support concavity", 1-2*Hh*F(".398") > 0)
check("support at 60", Hl-F(".398") > F(".468") > F(".398"))
check("support at 14", F(".2941")*F(".9702")+F(".490")*F(".2418")
      > F(".40") > F(".398"))
check("support increasing through 14", F(".490")*cl(14)-dh*sh(14) > 0)
check("support at 8", F(".2941")*F(".9902")+F(".490")*F(".1391") > F(".359"))
check("Y bound", rh**2-(F(".359")+Hl)**2 < F(".31")**2)
check("steeper secant", 2*bl > F("2.85")*(half+F(".31")))
check("small u estimate", F("2.32")-F(".295")*(1+F("2.32")*F(".070"))/F(".486")
      > F("1.60"))
check("large u estimate", F("2.85")-F(".295")*(1+F("2.85")*F(".123"))/F(".486")
      > 2)
check("cot 30", ch(30) < 2*sl(30))
check("angle ranges for bracketing", 60-16 == 44 and 60+16 == 76
      and 44-8 == 36 and 76+8 == 84 and 44-14 == 30 and 76+14 == 90)
check("owner inner support", -F(".398")-F("1.264")*F(".276") > -F(".75"))
check("other outer vertex", -F("1.16")*cl(30)+half*sh(30) < -F(".754") < -F(".75"))
ring_checks = len(tests) - pi_checks

# gap-groups.md: there is no lower reference-radius hypothesis here.
# Only rh and the upper bounds derived from it may be used.
s0, dmax = F(".2775"), F(".2943")
check("group upper level", dh < dmax)
check("group lower level", Hl-2*dh > s0)
check("core/wing cutoff", rh-s0 < cl(9))
check("core/wing intervals", 30-9 == 21 and 30+9 == 39 and 60-39 == 21)
check("central support endpoint", half-(dmax-s0)/(2*Hl) > F(".490") > F(".489"))
check("own-side support at 21", s0*cl(21)+F(".489")*sl(21) > F(".398"))
check("own-side support at 60", s0*cl(60)+F(".489")*sl(60) > F(".398"))
check("wing upper level", rh-Hl < F(".398"))

# Core estimates, including both possible relative signs of beta and z.
def f(z):
    return z*(F(".86")+F(".4")*abs(z)+F(".4")*z*z)


check("first derivative", half/bh > F(".43"))
check("second derivative", 1/rh > F(".78") == 2*F(".39"))
check("core linear coefficient", F(".43")*cl(21) > sh(21))
check("core quadratic coefficient", F(".39")*cl(21) > F(".36"))
check("core z bound", dmax-s0 < F(".36")*F(".22")**2)
check("core beta bound", dmax*ch(20) < s0)
check("core u positive", s0-F(".22")*sh(21) > F(".19"))
check("core nearest normal", F(".22") < 2*Hl*(F(".19")+2*Hl/3))
check("opposite-sign angle", max(rad_hi(20),f(F(".22"))) < F(".39"))
check("like-sign z bound", dmax-s0 < F(".43")*F(".04"))
check("like-sign angle", rad_hi(20)+f(F(".04")) < F(".39"))

# Wing bounds needed outside the exhaustive integer interval routine.
check("wing nearest normal", F(".55") < 2*Hl*(F(".27")+Hl/3))
check("wing inward separator excluded", -(Hl+F(".27"))*cl(42)+F(".55")*sh(42)
      < -F(".47") < -F(".398"))
check("initial angular cover", 0 < rad_hi(21) < F(".367"))
check("coarse cosine in interval checker", 1-F(".367")**2/2 > F(".9"))
check("two-wing D in trig domain", -F(".5") < pl/3-2*F(".367")
      < ph/3+2*F(".367") < F("4.5"))
check("fixed pi/3 enclosure", F("1.047196666") < pl/3 and ph/3 < F("1.047200000"))

# Combinatorial spacing comparisons. The lower slope 0.043 uses radians.
M, m, G = F(".836"), F(".558"), F(".793")
check("disjoint sectors", 2*M < 2*pl/3)
check("at most three pieces", 2*M < 3*G)
check("at most one core", 2*F(".39") < G)
check("triple wing angle", 2*G-M == F(".750"))
check("triple core angle", M-G == F(".043"))
check("facing-wing contradiction", 2*ph/3-(2*G-M)-m < G)
check("wing offset in a core group", G-F(".39") == F(".403"))
check("equality-core exclusion", rad_lo(13) > M-G)
group_checks = len(tests)-pi_checks-ring_checks

print(f"Verified {len(tests)} rational comparisons: {pi_checks} pi bounds, "
      f"{ring_checks} large-side estimates, {group_checks} group estimates.")
