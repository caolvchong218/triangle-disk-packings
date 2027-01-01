# Rigidity at the four-triangle radius

**Theorem.** Let $H=\sqrt{3}/2$, let $w$ be the root in $(.13,.14)$ of
$w^4+30w^2-72w+9=0$, and put $R=H(1+w)$. Four closed unit equilateral triangles with disjoint interiors in the closed disk of radius $R$ centered at $O$ have exactly one arrangement up to orthogonal transformations fixing $O$ and permutations of the triangles. It is the arrangement in §1 of the [four-triangle manuscript](../papers/four/four-en.pdf).

The [minimum-radius theorem](../TrianglePacking/OptimalFour.lean) establishes optimality and isolates the root. The [rigidity theorem](../TrianglePacking/UniqueFour.lean) shows that all optimal arrangements are congruent. This note gives a geometric proof of that second assertion.

The key equality can occur along a path of two arrows. The path then has two consecutive angles of $60^\circ$ and depths $0,u,t$. For the fourth triangle, testing against the two shallower members of this path gives incompatible bounds on any nonzero displacement.

## 1. Closed-disk estimates

Use the notation of the manuscript,

$$
t=Hw,\qquad q=\frac{w(1-w)}{3-w},\qquad u=Hq,\qquad
p_*=w-q/2,\qquad v=w/2-q.
$$

For $-u\le s\le t$ put

$$
g(s)=\frac12-\sqrt{R^2-(H+s)^2},\qquad f(s)=\frac{s}{2}+Hg(s).
$$

The identities in (1) of the manuscript give $g(0)=q$, $g(u)=p_*$, $f(0)=u$ and $f(u)=t$. We will use

$$
\begin{aligned}
 .11457 &< t < .11458, & .04002 &< q < .04004,\\
 .03466 &< u < .03468, & .11226 &< p_* < .11230.
\end{aligned}
$$

Throughout, finite decimals represent rationals. See [the rational checks](../checks/constants.py) for selected comparisons in the radius proof. All linear estimates involving a change of angle use radians.

Both $g$ and $f$ are increasing and convex. This follows from
$g'(s)=(H+s)/\sqrt{R^2-(H+s)^2}$ on the interval before the right endpoint and continuity at $t$. In particular $g'(0)>1.8$ and $2.12<f'(0)<2.14$. Thus for $0\le x\le t$,

$$
f(x)-x\ge u+1.12x,\qquad f(.056)-.056>t,\qquad
x-u<.20g(x),\qquad x<.34g(x). \tag{1}
$$

The second comparison follows by squaring. The last two follow from
$x-\lambda g(x)\le R\sqrt{1+\lambda^2}-H-\lambda/2$ at $\lambda=.20,.34$. These last inequalities remain strict at the closed radius.

Call a triangle exterior when $O$ is outside its open interior. Choose a side with outward unit normal $n$ and support $-x\le0$. In the orthonormal frame $(n,e)$, with $e$ the counterclockwise quarter-turn of $n$, the vertices are

$$
(-x,z+1/2),\qquad (-x,z-1/2),\qquad (-(H+x),z).
$$

The last vertex gives $0\le x\le t$ and $p:=1/2-|z|\ge g(x)>0$. The foot $(-x,0)$ lies inside the side, so every unit-direction support is at least $-x$. The other side supports are

$$
s_0=x/2+Hp\ge f(x),\qquad x/2+H(1-p)\ge H/2>t.
$$

This proves uniqueness of $n$, the principal normal. Call the side of support $s_0$ secondary when $p<1/2$. A tie cannot supply a nonprincipal separating side.

For every pair there is a weak separating line along a side of one of the triangles. This follows from the separating-side argument in §2 of the manuscript, or from [weak separation](../TrianglePacking/Separation.lean) and [the finite separating-axis reduction](../TrianglePacking/Axis.lean). If one triangle supplies a side of support $k$ in direction $d$, the other has support at most $-k$ in direction $-d$.

## 2. Arrows with both endpoints included

For an exterior pair write $\gamma$ for the smaller angle between its principal normals. **We include $\gamma=120^\circ$ in the arrow rule.** If $\gamma\le120^\circ$, the depths are distinct. Direct the arrow from smaller depth $x$ to larger depth $y$, and let $p$ be the shorter tangent length at its tail. Then

$$
\gamma>48^\circ,\qquad x<.056,\qquad p<.165,\qquad
y\ge u+1.12x. \tag{2}
$$

A counterclockwise arrow has the shorter endpoint at its tail in direction $-e$. A clockwise arrow has it in direction $+e$. In particular a normal cannot send arrows in both directions. The two additional rules needed for equality are

$$
\begin{aligned}
y=u &\ \Longrightarrow\ x=0,\quad p=q,\quad
    \gamma\in\{60^\circ,120^\circ\},\\
\gamma\le85^\circ,\ x\ge u &\ \Longrightarrow\
    x=u,\quad p=p_*,\quad y=t,\quad\gamma=60^\circ.
\end{aligned} \tag{3}
$$

**Secondary separator.** Let its owner have depth $x$. The other triangle has depth $y\ge s_0\ge f(x)$, hence $x\le u$. If $\delta$ is the unsigned deviation of the opposite of this secondary normal from the other principal normal, the two endpoints give

$$
y\cos\delta\ge s_0+g(y)\sin\delta .
$$

Thus $\delta<90^\circ$ and $\tan\delta\le(y-s_0)/g(y)<.20$ by (1), so $\delta<12^\circ$. The opposite of the secondary normal is $60^\circ$ from the principal normal toward the long endpoint. Hence $48^\circ<\gamma<72^\circ$ with the stated orientation. This restriction on a secondary separator holds at any pair angle. If $y=u$, equality forces $x=0,p=q,\delta=0$. If $x\ge u$, equality forces $x=u,p=p_*,y=t,\delta=0$.

**Principal separator.** Let its owner have depth $y$. For $60^\circ\le\gamma\le120^\circ$, projecting the other triangle's endpoint toward the test direction gives

$$
y\ge x\cos\gamma+p\sin\gamma\ge Hp-x/2\ge f(x)-x.
$$

If that endpoint were the longer one, the bound would be at least $H/2-t/2>t$. For $0\le\gamma\le60^\circ$ the apex gives

$$
y\ge(H+x)\cos\gamma-(1/2-p)\sin\gamma\ge x/2+Hp.
$$

The last inequality is strict below $60^\circ$. Testing toward the longer endpoint would give at least $H/2$. At zero angle the apex alone already exceeds $t$. For a counterclockwise turn, negating the owner's normal puts the test direction on the negative tangent side of the tail. This proves the orientation, also at $120^\circ$.

In either case $y\ge f(x)-x$, so (1) gives the rise in (2) and $y>x$. Monotonicity of $f(x)-x$ gives $x<.056$, then $p\le(t+x/2)/H<.165$. The apex bound at $\gamma\le48^\circ$ is at least
$H\cos48^\circ-(1/2-q)\sin48^\circ>t$. If $y=u$, first $x=0$, then $p=q$, and equality requires $\gamma=60^\circ$ or $120^\circ$. If $x\ge u$ and $\gamma\le60^\circ$, the apex gives $y\ge f(x)\ge t$ with equality only as in (3). On $[60^\circ,85^\circ]$ the endpoint gives

$$
y\ge u\cos\gamma+p_*\sin\gamma .
$$

This concave function equals $t$ at $60^\circ$ and exceeds $.1148>t$ at $85^\circ$. Thus equality is possible only at $60^\circ$, where $x=u,p=p_*,y=t$ are forced. This proves (2)–(3).

### Two successive arrows

Consider $L\to M\to N$ along one cyclic direction. Write the gaps as $\alpha,\beta$ and the middle depth as $m$. By (2), $u\le m<.056$ and the initial depth is below $.02$. Three consecutive arrows in one direction are impossible, since a second middle depth would be at least $2.12u>.056$.

The first gap exceeds $58^\circ$. Otherwise a principal test gives
$m\ge H\cos58^\circ-(1/2-q)\sin58^\circ>.068$. For a secondary test the direction overshoots $M$ by at least $2^\circ$ and less than $12^\circ$ along the path, toward the long endpoint at $M$ by its outgoing arrow. This forces $m\ge u+.835\sin2^\circ>.056$.

If $\beta>85^\circ$, then $\alpha+\beta>143^\circ$. Otherwise (3) applied first to the second arrow gives $m=u$, $\beta=60^\circ$ and final depth $t$. The first arrow now starts at depth zero and has angle $60^\circ$ or $120^\circ$. Consequently **every two-step path either spans more than $143^\circ$ or has precisely the data**

$$
(\alpha,\beta)=(60^\circ,60^\circ),\qquad
(x_L,x_M,x_N)=(0,u,t),\qquad
(p_L,p_M,p_N)=(q,p_*,1/2). \tag{4}
$$

Here $p_N=1/2$ follows from the apex bound at depth $t$.

## 3. Excluding a strictly center-containing triangle

Suppose $I$ contains $O$ strictly. Its three side supports $a,b,c$ are positive and sum to $H$. Label them with $c$ largest and the normals in counterclockwise order. Every other triangle is exterior. Its depth $x$ is **positive**. Indeed, a side of $I$ that separates has support at most $x$. Otherwise the exterior must use its principal side and $0<h_I(-n)\le x$.

Between the normals of supports $a,b$, a direction at angle $d$ from the first has support

$$
h_I=\frac{a\sin(120^\circ-d)+b\sin d}{H},
$$

by projecting their common vertex. The analogous formula holds in the other sectors. The coefficients sum to at least one, so $\min(a,b,c)\le x\le t$ and $c\ge(H-t)/2>.375$.

Reverse all exterior principal normals, preserving their cyclic orientation. All three lie in the sector from the $a$-normal to the $b$-normal extended by less than $19^\circ$ at each end. If $I$ supplies the side, that side is one of $a,b$ and the deviation satisfies $\tan d\le x/g(x)<.34<\tan19^\circ$. If the exterior supplies the side and its reversed normal is outside the sector, $c\sin d\le Hx$ in the adjacent sector. Since $0\le d\le120^\circ$ and $Ht/.375<\sin16^\circ$, we have $d<16^\circ$.

Order the three reversed normals there. Their span $\Gamma$ is below $158^\circ$. Each successive gap is below $120^\circ$ because the other exceeds $48^\circ$. Their arrows either form a path or meet in the middle. At an endpoint sending an arrow into the span, a positive outward deviation $d$ tests the long endpoint when $I$ supplies the side. In fact, the turn from the reversed normal toward the adjacent central normal points into the span, and negating both normals preserves this turn. The other small central side is too far away to supply a separator. Thus the two possible tests give respectively

$$
\tan d\le x/.835,\qquad \sin d\le Hx/.375 .
$$

The initial endpoint of a path has $x<.02$, so its outward deviation is below $3^\circ$. The span is then less than $142^\circ$, and (4) is impossible because all exterior depths are positive.

For arrows meeting in the middle, let the two endpoint depths be $x,y$. Both are below $.056$, so their outward deviations are below $8^\circ$. If $\Gamma\le120^\circ$, both individual gaps are below $72^\circ$, hence $x,y\le u$ by (3). Their mutual arrow would have head strictly above $u$ by (2) and positivity of its tail. This contradiction proves $\Gamma>120^\circ$.

Both endpoints must now lie within $8^\circ$ of their respective sector boundaries. Each is at most $8^\circ$ outside, and moving either at least $8^\circ$ inside would leave span below $120^\circ$. It follows that $a\le x$, $b\le y$ by the side test or the support formula, since $\sin(120^\circ-d)\ge H$ for $0\le d\le8^\circ$. Thus $c\ge H-.112>.75$.

For an outward deviation at the first endpoint we have either $x\cos d\ge a+.835\sin d$ or $x\ge a+c\sin d/H$. Using $\sin d\ge.99d$ gives $d\le1.3(x-a)$ in radians. The same bound holds for a signed inward deviation since the right-hand side is nonnegative. At the second endpoint use $1.3(y-b)$. It follows that

$$
0<\eta:=\Gamma-120^\circ\le1.3(x-a+y-b)<1.3\cdot.112<9^\circ.
$$

Each gap is now below $81^\circ$, hence $x,y\le u$. Only a principal side separates the two endpoints. Interchange them and their associated supports if necessary so that its owner has depth $x$. In the frame at the $b$-normal, the opposite vertex of $I$ is $(b-H,z)$ with $|z|\le1/2-g(-b)$. Therefore

$$
a=-b/2+H(1/2\pm z)\ge f(-b)\ge u-2.14b,\qquad
\eta\le1.3(y+1.14b)\le1.3\cdot 2.14y .
$$

Here $0<b\le y\le u$ puts $-b$ in the domain of $f$. For later use observe that, whenever $0\le y\le u$ and $0\le\eta\le10^\circ$,

$$
g(y)\sin(60^\circ-\eta)-y\cos(60^\circ-\eta)
\ge u+1.12y-.15\eta . \tag{5}
$$

Indeed, at zero the left side is $f(y)-y$, and the derivative in radians has absolute value at most $g(u)+u<.15$. Projecting the other endpoint triangle onto the opposite of the owner's normal gives

$$
x\ge u+1.12y-.15\eta
\ge u+(1.12-.15\cdot1.3\cdot2.14)y>u .
$$

The final strict inequality uses $y>0$. This excludes $I$ even at the closed radius.

## 4. The four exterior normals

Order the four principal normals cyclically. Call a successive gap **large** if it is strictly greater than $120^\circ$. All gaps exceed $48^\circ$. There is a large gap because otherwise a minimum-depth normal would send arrows both ways. There are at most two large gaps.

We use two consequences of the principal tests. In each test below the gap being tested is at most $170^\circ$, so it is the smaller angle. A directed gap above $180^\circ$ already exceeds either claimed threshold.

* **Both ends send arrows away.** A large gap with this property exceeds $170^\circ$. Otherwise the test toward either target sees its long endpoint at an angle between $10^\circ$ and $60^\circ$. The projected support is at least $.835\sin10^\circ-.056>.056$, larger than the testing depth.
* **A low end sends an arrow away from a high end.** If the departing end has depth $x\le u$ and its neighbor across the large gap has depth $y\ge u$, that gap exceeds $140^\circ$. Otherwise testing the departing end gives at least $.835\sin40^\circ-.056>t$. Testing the other end gives at least

$$
g(y)\sin40^\circ-y\cos40^\circ
\ge p_*\sin40^\circ-u\cos40^\circ>u.
$$

The first inequality follows from $g'(0)>1.8$ and $1.8\sin40^\circ>\cos40^\circ$. This lower bound for the test of a depth $y\ge u$ holds throughout $[120^\circ,140^\circ]$, including the left endpoint.

**Two large gaps.** The two remaining gaps have sum strictly below $120^\circ$, and both are below $72^\circ$. Each arrow therefore starts at a depth at most $u$ and ends at a depth at least $u$.

If the gaps are adjacent, a path contradicts (4) and a fork is impossible. For a common head the outer endpoints both have depth at most $u$ and mutual angle strictly between $96^\circ$ and $120^\circ$. An arrow between them would have head depth $u$, contradicting the first line of (3).

If the gaps are disjoint and their arrows have opposite cyclic directions, one large gap has both ends sending arrows away. The total exceeds $170^\circ+120^\circ+2\cdot48^\circ>360^\circ$. For the same cyclic direction each large gap has a departing low end and a high neighbor. The total exceeds $2\cdot140^\circ+2\cdot48^\circ>360^\circ$. Thus two large gaps are impossible.

**One large gap.** The other three gaps form a chain. No vertex sends arrows both ways, and three consecutive arrows in one direction are impossible. After reflecting and labeling if necessary, the counterclockwise order and arrows are

$$
D\longrightarrow B\longrightarrow A\longleftarrow C .
$$

Both ends send arrows away from the large gap $CD$, so it exceeds $170^\circ$. If the path $D\to B\to A$ spanned more than $143^\circ$, the total would exceed $170^\circ+143^\circ+48^\circ=361^\circ$. Hence (4) holds. Set the principal angles of $D,B,A$ equal to $0^\circ,60^\circ,120^\circ$. Their depths are $0,u,t$ and their short lengths are $q,p_*,1/2$.

## 5. Fixing the last triangle

Write the angle of $C$ as $180^\circ+\varepsilon$ and its depth as $x$. The gap $AC$ is $60^\circ+\varepsilon>48^\circ$, while $CD$ is $180^\circ-\varepsilon>170^\circ$. Thus $-12^\circ<\varepsilon<10^\circ$. The arrow $C\to A$ gives $x\le u$ by (3).

If $\varepsilon<0$, the gap $BC$ is strictly between $108^\circ$ and $120^\circ$. Its two depths are at most $u$, so its arrow has head depth $u$. This contradicts the angle restriction in (3).

Suppose $0\le\varepsilon<10^\circ$. The pair $BC$ has gap $120^\circ+\varepsilon$. Only a principal separator is possible, and $C$ cannot supply it. Indeed, testing $B$ of depth $u$ gives more than $u$ by the bound on $[120^\circ,140^\circ]$ in §4. Thus $B$ supplies the side. Applying (5) to the short length of $C$ gives

$$
u\ge g(x)\sin(60^\circ-\varepsilon)-x\cos(60^\circ-\varepsilon)
\ge u+1.12x-.15\varepsilon .
$$

In particular $1.12x\le.15\varepsilon$.

Now test $CD$. Its gap is $180^\circ-\varepsilon$, and each principal test sees a long endpoint. Writing $\operatorname{Rot}_\theta$ for counterclockwise rotation, we have $-n_C=\operatorname{Rot}_\varepsilon(n_D)$ and $-n_D=\operatorname{Rot}_{-\varepsilon}(n_C)$. These are the directions of the outgoing arrows. At zero deviation both endpoints have the same projection, so the long endpoint remains a valid test. If $C$ supplies the side we obtain $x\ge.835\sin\varepsilon$ since $D$ has depth zero. If $D$ supplies it we obtain $x\cos\varepsilon\ge.835\sin\varepsilon$. Either way

$$
.835\sin\varepsilon\le x\le\frac{.15}{1.12}\varepsilon .
$$

Since $\sin\varepsilon\ge2\varepsilon/\pi$ on $[0,\pi/2]$, this forces $\varepsilon=0$ and $x=0$. At the resulting $120^\circ$ gap the arrow $C\to B$ has head depth $u$. The first line of (3) forces $p_C=q$.

## 6. Reconstruction

Rotate all four normals by $60^\circ$. The directions of the arrows fix the signs of the signed midpoint offsets $z$. The complete frame data are

| Triangle | Principal azimuth | Depth | Offset $z$ |
|---|---:|---:|---:|
| $D$ | $60^\circ$ | $0$ | $1/2-q$ |
| $B$ | $120^\circ$ | $u$ | $1/2-p_*$ |
| $A$ | $180^\circ$ | $t$ | $0$ |
| $C$ | $240^\circ$ | $0$ | $q-1/2$ |

Each row uniquely gives the three vertices $-xn+(z\pm1/2)e$ and $-(H+x)n+ze$. For $P=(u,-q/2)$ and $Q=(u-H,1/2-q/2)$ these are

$$
\begin{array}{c|ccc}
A&(t,1/2)&(t,-1/2)&(R,0)\\
B&(t,v)&(t-H,v-1/2)&(t,v-1)\\
C&P&Q&(u,1-q/2)\\
D&P&Q&(u-H,-1/2-q/2).
\end{array}
$$

These are the vertices of the feasible packing in §1 of the manuscript. In particular the two depth-zero triangles share the whole edge $PQ$. The only choices in obtaining the table were relabeling, a possible reflection and a common rotation. This proves the theorem.
