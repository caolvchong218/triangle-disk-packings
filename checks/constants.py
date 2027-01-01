"""Recheck numerical inequalities in the two geometric proofs, using rationals.

Run python -I -B constants.py. No dependencies and no input data.
This checks arithmetic only. The geometric arguments are in the manuscripts.
"""
from fractions import Fraction as F
from math import factorial
from functools import lru_cache
Q=F
checks=0
def test(statement, what):
    global checks
    if not statement:
        raise ArithmeticError(what)
    checks+=1

def atan_sum(n,k):
    return sum(F((-1)**j,(2*j+1)*n**(2*j+1)) for j in range(k))

# Machin identity, arctangent alternating sums.
lo,hi=Q("3.14159265358979"),Q("3.14159265358980")
test(lo < 16*atan_sum(5,14)-4*atan_sum(239,5)
     < 16*atan_sum(5,15)-4*atan_sum(239,4) < hi,"pi")

def sine_series(x,k):
    return sum((-1)**j*x**(2*j+1)/factorial(2*j+1) for j in range(k))

@lru_cache(None)
def sin_bounds(deg):
    test(0<=deg<=90,"angle")
    if deg==90:
        return Q(1),Q(1)
    return sine_series(lo*deg/180,8),sine_series(hi*deg/180,9)
def s(d): return sin_bounds(d)[0]
def S(d): return sin_bounds(d)[1]
def c(d): return s(90-d)
def C(d): return S(90-d)

h,H=Q(".8660254037844386"),Q(".8660254037844387")
test(h*h<F(3,4)<H*H,"altitude")
l,k=Q(".10102051443364"),Q(".10102051443365")
test(l*l-10*l+1>0>k*k-10*k+1,"3: q")
t,T=h*l,H*k
test(Q(".953511735587")<h+t<H+T<Q(".953511735588"),"3: R")
test(min(h+t-Q(1,2),h+t-1+l)>0 and F(1,4)+T*T<(h+t)**2,"3: construction")
test(h/(F(1,2)-l)>F(13,6) and H*H/(F(1,2)-k)<2,"3: tangent")
test((F(1,2)+F(9,2)*h)**2>(H+T)**2*F(85,4),"3: Cauchy")
test(H*Q(".32")/2+F(1,2)<Q(".64") and h-Q(".64")*Q(".32")>Q(".661"),"3: sine")
test(F(1,2)+H*Q(".32")<Q(".78"),"3: cosine")
test(Q(".661")*F(13,6)-Q(".78")-Q("6.4")*k>0,"3: deficit")
test(2*H*T/(h-T)<Q(".20")<sine_series(Q(".21"),2),"3: sector escape")
test(F(4,9)+Q(".21")<lo/3 and 2*hi/3+Q(".42")<lo,"3: arc lengths")
test((h-2*T)*(1-Q(".21")**2/6)/H>F(1,2),"3: drift")
test(F(20,63)<Q(".32") and F(5,9)/t<10 and 1/l<10,"3: two bounds")
test(2*T<Q(".32") and 2*(1-k)/hi>F(1,2),"3: rigidity")
print("Three triangles: all numerical checks passed.")

def polynomial(x): return x**4+30*x*x-72*x+9
w,W=Q(".13229695665526"),Q(".13229695665528")
test(polynomial(w)>0>polynomial(W) and 4*Q(".14")**3+60*Q(".14")<72,"4: quartic")
r,R=h*(1+w),H*(1+W)
test(Q(".980597929091")<r<R<Q(".980597929092"),"4: R")
q,b=w*(1-W)/(3-w),W*(1-w)/(3-W)
t,T=h*w,H*W
u,U=h*q,H*b
p,P=w-b/2,W-q/2
v,V=w/2-b,W/2-q
test(Q(".04002")<q<b<Q(".04004") and Q(".03466")<u<U<Q(".03468"),"4: q,u")
test(Q(".11457")<t<T<Q(".11458") and Q(".11226")<p<P<Q(".11230"),"4: t,p")
test(0<v<V<F(1,2) and T*T+F(1,4)<r*r and (H-t)**2+(F(1,2)-v)**2<r*r
     and U*U+b*b/4<r*r and (H-u)**2+(F(1,2)-q/2)**2<r*r,"4: other vertices")
test(Q("2.12")<F(1,2)+F(3,4)/(F(1,2)-q)<F(1,2)+F(3,4)/(F(1,2)-b)<Q("2.14"),"4: derivative")
test(h/(F(1,2)-q)>Q("1.8"),"4: g slope")
x=Q(".056")
test((F(1,2)-(T+x/2)/h)**2>R**2-(h+x)**2>0 and F(1,2)>(T+x/2)/h,"4: f(.056)")
for lam,d in [(Q(".20"),u),(Q(".34"),0)]:
    test(R*R*(1+lam**2)<(h+lam/2+d)**2,"4: Cauchy")
test(s(12)>Q(".20")*C(12) and s(19)>Q(".34")*C(19),"4: tangent angles")
test((T+x/2)/h<Q(".165") and (h-T)/2>T,"4: short end")
for degree,target in [(58,Q(".068")),(48,T)]:
    test(h*c(degree)-(F(1,2)-q)*S(degree)>target,"4: apex")
test(u*c(85)+p*s(85)>Q(".1148")>T,"4: 85")
test(u+Q("1.12")*Q(".02")>x and Q("2.12")*u>x,"4: path depths")
test(u+Q(".835")*s(2)>x,"4: 2")
test(Q(".835")*s(10)-x>x and Q(".835")*s(40)-x>T,"4: long ends")
test(Q("1.8")*s(40)>C(40) and p*s(40)-U*C(40)>U,"4: reverse test")
test((h-T)/2>Q(".375") and H*T/Q(".375")<s(16),"4: sector")
for z,deg in [(Q(".02"),3),(x,8)]:
    test(z/Q(".835")<s(deg) and H*z/Q(".375")<s(deg),"4: endpoint drift")
test(h-2*x>Q(".75") and 1-(8*hi/180)**2/6>Q(".99"),"4: refined support")
test(Q("1.3")*Q(".99")*min(Q(".835"),Q(".75")/H)>1 and Q("1.3")*2*x<lo/20,"4: excess")
test(P+U<Q(".15") and Q("1.12")>Q(".15")*Q("1.3")*Q("2.14"),"4: last estimate")
print("Four triangles: all numerical checks passed.")
print("PASS:",checks,"rational checks including trigonometric domains.")
