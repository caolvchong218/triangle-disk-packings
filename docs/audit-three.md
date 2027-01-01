# Review of the three-triangle argument

This review checks the written proof in *Three unit equilateral triangles in a disk*, dated 1 January 2027. It covers arbitrary independent rotations, tangencies, uniqueness and capacity. The equation numbers refer to the manuscript.

## Verdict

I found no mathematical error in the lower bound or the equality classification. The main points that merit expansion are the domain of $g(-b)$, the two branches of the sine bound in §3 and the choice of the long endpoint in §4. The checks below supply the intermediate steps. This AI-assisted review of the written argument has not undergone external peer review.

## What Lean proves

**Minimum radius.** [`TrianglePacking.optimalThree`](../TrianglePacking/OptimalThree.lean) proves that $3(\sqrt3-\sqrt2)$ is the least radius among all Cartesian packings of three unit equilateral triangles. The [`Packing` predicate](../TrianglePacking/Solid.lean) quantifies over all points of the filled triangles using barycentric coordinates. It requires disjoint interiors and permits boundary contact. It puts no conditions on relative rotations, contact patterns or symmetry.

The [construction](../TrianglePacking/UpperThree.lean) and lower bound use the same predicate. For the lower bound, [separation](../TrianglePacking/Separation.lean) and [the separating-side lemma](../TrianglePacking/Axis.lean) derive the needed tests from disjoint interiors. [Side frames](../TrianglePacking/Frame.lean) allow either order of the endpoints. [Classification](../TrianglePacking/Classify.lean) and [the central case](../TrianglePacking/Center.lean) feed into `threeLayout`, which derives the coordinate model from a Cartesian packing. The theorem then applies [`lowerThreeCharts`](../TrianglePacking/ThreeModel.lean). The coordinate reduction is proved within this chain.

Running `#print axioms` on both `TrianglePacking.threeLayout` and `TrianglePacking.optimalThree` returned only `propext`, `Classical.choice` and `Quot.sound`.

**Uniqueness and capacity.** The proof of `optimalThree` rules out every strictly smaller radius. The separate theorem [`uniqueThree`](../TrianglePacking/UniqueThree.lean) formalizes the classification of all equality cases up to orthogonal transformations and relabeling discussed in §4 below. Capacity follows independently of this classification. The [parameter bounds](../TrianglePacking/Parameters.lean) give $q_3<0.10103<0.13<w_4$, so $R_3=H(1+q_3)<H(1+w_4)=R_4$. The [four-triangle lower bound](../TrianglePacking/OptimalFour.lean) therefore excludes any fourth triangle at radius $R_3$.

## Construction and separation (§1)

Let $H=\sqrt3/2$, $q=5-2\sqrt6$, $t=Hq$ and $R=H+t$. The displayed points satisfy $P=-q(1/2,-H)$ and $Q=(1-q)(1/2,-H)$, so $O$ lies strictly between them. The remaining vertices $U,V$ are on opposite sides of $PQ$, and both lower triangles lie in $Y\le t$ while $A$ lies in $Y\ge t$. The edges have length one. The identity $q^2-10q+1=0$ gives $R^2=1-q+q^2$. Subtracting the squared norms of $P,Q$ and either base endpoint of $A$ from $R^2$ gives $1-q,q$ and $1/2+2Ht$, respectively. Thus precisely $W,U,V$ lie on the circle.

For the separating-side argument, suppose $0$ were interior to $E-F$. Choose $e,f$ interior to $E,F$. For sufficiently small $\epsilon>0$ there are $e'\in E,f'\in F$ with $e'-f'=-\epsilon(e-f)$. Then $(e'+\epsilon e)/(1+\epsilon)=(f'+\epsilon f)/(1+\epsilon)$ belongs to both interiors, a contradiction. Consequently some edge inequality of the difference polygon is violated or tight at zero. Its exposed face is the sum of the exposed faces of $E$ and $-F$, at least one an edge. If the edge comes from $-F$, exchange the triangles and negate the normal. This proves the claimed weak separation even at a vertex contact.

Translation preserves the sum of side supports since the three normals sum to zero. Evaluating at the centroid gives $H$. The coefficients in (1) sum to $2\cos(60^\circ-\theta)$, strictly greater than one inside the sector and equal to one at its ends.

## Outer triangles and angular endpoints (§2)

With unit tangent $m$ perpendicular to $n$, the side endpoints and apex are

$$
-xn+(s\pm1/2)m,\qquad -(H+x)n+sm .
$$

The apex bound gives $0\le x\le t$ and $|s|\le 1/2-g(x)\le 1/2-q$. Thus the perpendicular foot is internal even at $x=0$. At $x=t$ the midpoint offset $s$ vanishes. Formula (2) follows by choosing the endpoint with the appropriate tangential sign. At $\theta=\pi$ the apex gives support $H+x$, so the endpoint estimate there introduces no extra equality case.

The manuscript's rational bounds imply $0.08748<t<0.08750$, $R<0.953526$ and $g'(0)>2.1705$. For the second part of (3), using $\sqrt{1+(9/2)^2}<4.609773$ gives a lower bound greater than $0.00155$. Thus $g(x)>(9/2)x$ throughout. Convexity at the right endpoint follows by continuity from the interior.

* For $60^\circ\le\theta\le120^\circ$ the bound $Hg(x)-x/2$ exceeds $t$ for $x>0$. At $x=0$ equality requires an endpoint angle and extent $q$. For $\theta>120^\circ$ the two remaining side supports are at least $t$ and the coefficients sum to more than one. This also proves uniqueness of the nonpositive side normal.
* A secondary separating side has support at least $t$, so it must face the other triangle's unique direction of support $-t$. The depths are $0,t$ and the primary normals are $60^\circ$ apart. Only one secondary side of the shallow triangle can have support $t$, since their sum is $H>2t$.
* For a primary separation $E\to F$, the tested angle on $F$ is $\theta=\pi-\operatorname{ang}(n_E,n_F)$. At $120^\circ$ the tested direction itself is a secondary normal, hence the pair is exceptional. The ordinary case has $\theta\le60^\circ$. At $60^\circ$ it requires $x=t,y=0$.

For $d\le0.32$ radians, the loss in $\sin(\pi/3-d)$ from $H$ is at most $(1/2+0.16H)d<0.64d$ for $d>0$. At $d=0$ the loss vanishes. The coefficient $0.661(13/6)-0.78-6.4q$ exceeds $0.00557$. The derivative of the right side of (2) for $F$ is $y\sin\theta+g(y)\cos\theta>0$ on $[0,\pi/3]$. Thus (4) holds, strictly for $y>0$, including the transition $10y=0.32$.

## Excluding a triangle containing the center (§3)

If $O$ lies inside $I$, even a boundary contact of another triangle with $O$ gives intersecting interiors by approximation from inside that triangle. The two depths are therefore positive. The sign in (5) follows from $\operatorname{ang}(-u,n_E)=\alpha$ and

$$
p+g(x)\sin\alpha\le x\cos\alpha,\qquad
g(x)\tan\alpha\le x-p/\cos\alpha\le x-p.
$$

The first inequality forces $\cos\alpha>0$. The same reasoning applies to $\beta$.

Write $L=2\pi/3$. For either direction outside the arc between the two smaller side normals, measure the excursion $e$ from the nearer end toward the largest normal. Then $0\le e\le L$ and $\sin e\le Ht/c\le 2Ht/(H-t)<0.195$. On $[0.21,L]$ the sine is bounded below by $\min(\sin 0.21,H)>0.2$, excluding the second branch. Both directions lie in $[-0.21,L+0.21]$, of length less than $\pi$. Their separation is at least $L-4/9$, so the smaller coordinate is at most $4/9+0.21$ and the larger at least $L-4/9-0.21$. We may name the matched sides $a,b$ without reversing the arrow $E\to F$.

The matched coefficient $\sin(L-|\delta|)/H$ is at least one because the deviation $|\delta|$ is below $\pi/3$. Thus $a\le p$, $b\le r$ and $c\ge H-2t$. For an outward excursion, $(c/H)\sin e\ge (1-2q)(2/\pi)e>e/2$ for $e>0$. Inward excursions only shorten the span. Combining the span bounds uses $2(p-a)\le(p-a)/g(x)$ and its counterpart, proving (6).

**Domain clarification.** Use the same formula for $g$ on $[-t,t]$. It is convex there, since $g''(x)=R^2/(R^2-(H+x)^2)^{3/2}>0$ in the interior. Here $0<b\le t$, so the apex constraint gives

$$
\frac{2a+b}{\sqrt3}\ge g(-b)\ge q-g'(0)b.
$$

Multiplying by $H$ and using $Hg'(0)<2$ gives $a+5b/2\ge t$. Interchanging the supports yields $a+b\ge4t/7$. The right side of (6) is at most $20/63<0.32$ since $(x-a)/g(x)\le (2/9)(1-a/t)$ and likewise for $y,b$. It is also at most $5b/(9t)+(y-b)/q<10y$ because both coefficients are below 10 and $y>0$. This excludes both alternatives in the minimum.

## Rigidity and capacity (§4)

If all pairs were ordinary, each successive circular gap would be at least $120^\circ$, forcing three equal gaps. Each pair would then have one depth zero and one depth $t$, impossible on a three-cycle. An exceptional pair therefore exists. Its depth-$t$ apex is at distance $R$, excluding every smaller disk after centering.

Normalize $n_A=(1,0)$, $n_C=(1/2,H)$ and take $m=(-H,1/2)$. Since $m\cdot(-n_A)=H$ and $h_C(-n_A)=t$, the endpoints of the chosen side of $C$ are $qm$ and $-(1-q)m$. The unique secondary normal attaining $t$ precludes a second exceptional partner of $C$, since it would have the same normal as $A$. A second exceptional partner of $A$ would have depth zero at angle $0^\circ$ or $120^\circ$ from $n_C$, both impossible for two depth-zero triangles.

The two ordinary constraints put $n_B$ at $240^\circ-w$, $0\le w\le\pi/3$. Its distance from $n_A$ is $120^\circ+w$ even at the antipodal endpoint. Whichever triangle supplies the separating side, $w\ge d(z)$ by monotonicity and $z\le t$.

* For $C\to B$, the test is at angle $w$ from $n_B$. Thus $w\le\tan w\le z/g(z)$. For $z>0$ this is below both $10z$ and $2/9$.
* For $B\to C$, the direction $-n_B$ has argument $60^\circ-w$, so its dot product with $m$ is $-\sin w$. The **long** endpoint gives $(1-q)\sin w\le z$, hence $w\le\pi z/[2(1-q)]\le 2z$. For $z>0$ this is below both $10z$ and $0.32$.

Each alternative forces $z=w=0$. Now $n_B=-n_C$ and $A\to B$ is forced by the $120^\circ$ equality case. The chosen sides of $B,C$ lie on the same line through $O$. Projection onto $-n_A$ increases strictly along $m$, so both have the endpoint $qm$ and hence the same unit segment. Opposite normals fix the two apices on opposite sides. The apex of $A$ is $-Rn_A$ and its base midpoint is $-tn_A$. The map $(X,Y)\mapsto(-Y,-X)$ takes the construction in the manuscript to exactly this normalization.

Finally the principal normal and depth are intrinsic to each triangle in the fixed disk. Four triangles would give four incidences of a depth-$t$ member among the four triples, yet the count must be three times the number of depth-$t$ triangles. This proves capacity three.
