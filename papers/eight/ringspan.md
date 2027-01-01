# Seven outer triangles must split into groups of 2, 2 and 3

This is a structural reduction for the eight-piece problem. It uses the [angular separation lemma](gap.md) with $G=.793$ radians, the [large-side lemma](ringmax.md), and the integer interval calculation in [ringspan.py](ringspan.py).

Let $1.26335\le R\le1.2634$ be a reference radius, $H=\sqrt3/2$, $h=H/3$ and $d=\sqrt{R^2-1/4}-H$. Consider any packing of eight closed unit equilateral triangles with disjoint interiors in this disk. Distances are measured from its center $O$. All angles below are in radians.

By the angular separation lemma there is a central triangle $I$ with $O$ in its open interior and three side levels $A,B,C<.398$, summing to $H$. In particular every level exceeds $H-.796>.070$. Each other triangle has an assigned angle $\omega$ and the circular distances between these seven angles exceed $G$.

The first angular check explicitly excludes a central largest level $A\ge .398$. Indeed for any triangle the maximum side level $\ell$ is at least $h+|C_{\rm tri}|/2$, where $C_{\rm tri}$ is its center. Thus $\ell<.398$ implies $|C_{\rm tri}|<2(.398-h)<h$, placing $O$ strictly inside the piece. If a triangle containing $O$ had $\ell\ge.398$, no other triangle could have $\ell<.398$. All eight would then satisfy the angular separation lemma, which is impossible since $8G>2\pi$. This also proves uniqueness of the central triangle and applicability of the angular estimate to all seven others. The separate narrow case $R-H<A<.398$ is included in the calculation below. In this case the group of side $A$ is empty because a cap containing any triangle has level at most $R-H$, whereas the other two groups together have at most five members by (1).

**Claim.** Each central level is at most $d$. The distance of the center of $I$ from $O$ is at most $2(d-h)$. Each outer triangle can be assigned to one of the three sides of $I$ as described below. Every such assignment gives group sizes $2,2,3$. In each group, $\omega$ is within $.844693751$ of the assigned central outward normal.

## 1. Assignment and cap bounds

Separate an outer triangle from $I$ along a side of either member of the pair. When $I$ supplies the side, assign the piece to that side. Otherwise assign it to a side of $I$ whose outward normal is closest in angle to the **opposite** of the outer triangle's separating normal. Ties and choices of separators can be resolved arbitrarily. Fix a choice for every piece.

For a group of level $B$ take its outward central normal as direction zero. If $I$ supplies that side, the group member lies in $x\ge B$. If the outer triangle supplies the separator, write $\delta$ for the signed turn from the central normal to the opposite of the separating normal, so that $u=|\delta|\le\pi/3$. If $A$ is the level on the side toward which it turns, the outer piece lies in the cap with normal at $\delta$ and level at least

$$
K_{A,B}(u)=B\cos u+\frac{2A+B}{\sqrt3}\sin u .
$$

Indeed this is the projection of the vertex common to those sides, the support of $I$ in that sector. For any positive $A,B$ this is at least $B$ on $[0,\pi/3]$ because the coefficient of $B$ equals $\sin(2\pi/3-u)/H\ge1$. Every cap containing a unit equilateral triangle has level at most $R-H<.398$ by the width bound.

For integers $70\le b\le397$, let $U[b]$ be an upper bound for $|\omega|$ in the frame of a cap $x\ge b/1000$ containing the piece. The verification of these bounds will be given in §3. They are nonincreasing in $b$, with $U[70]\le1.24$.

Write $D(a,b)$ for the upper bound computed by the function **excursion** in the checker, where $a,b$ are integer lower bounds for $1000A,1000B$. We use it only for $a\ge b$. The calculation bounds

$$
u+U\left[\left\lfloor 1000 K_{a/1000,b/1000}(u)\right\rfloor\right],
\qquad 0\le u\le\pi/3
$$

whenever the cap is feasible. In particular it also covers the case of the central separator at $u=0$. Because $K$ increases in both level arguments, this is an upper bound on the angular excursion toward the neighboring side $A$, measured from the normal of side $B$, for pieces whose reversed separating normal turns toward $A$. The checker takes a maximum with $.2$ to make the bound uniform for the other possibilities below.

## 2. Two groups fit in a short arc

Order $A\ge C\ge B$ and reflect if necessary so that the normals of $B,C$ have azimuths $0,2\pi/3$, respectively. Let $b=\lfloor1000B\rfloor$, $c=\lfloor1000C\rfloor$, and

$$
a=\max(c,866-b-c-2).
$$

Then $a\le1000A$ since $A=H-B-C$. The assigned angles of all the pieces from the two groups $B,C$ admit lifts in the interval

$$
[-D(a,b),\ 2\pi/3+D(a,c)]. \tag{1}
$$

For example a piece in group $B$ whose separating normal is reversed toward $A$ lies between $-D(a,b)$ and $1.24$. If that normal is reversed toward $C$, the angle is at least $-U[b]\ge-D(a,b)$ and at most $\pi/3+1.24<2\pi/3+.2$. A central separator is covered by $u=0$. Reflection gives the other endpoint. These choices of lifts do not depend on a cyclic ordering of the pieces.

The checker verifies over all possible pairs of bins that
$D(a,b)+D(a,c)\le1.852339464$. Thus (1) has length below $3.948339464<5G$. Six different assigned angles could not lie in this interval, since their five intervening gaps would each exceed $G$. The two smaller groups have at most five members together. Hence at least two members must be assigned to a largest side.

By the large-side lemma this requires $A\le d$. Every central level is now in $[H-2d,d]\subset(.277,.295)$. For the center of $I$ with position vector $v$, one of the three outward normals has projection of $v$ at least $|v|/2$. The corresponding level equals $h$ plus that projection, so $|v|\le2(d-h)$.

Apply the same excursion calculation **in both senses** to any group using the common lower bounds $a=b=277$ for the two involved levels. The reference function $K_{.277,.277}$ is increasing on $[0,\pi/3]$, and is at most the actual support irrespective of the order of the two levels. This gives

$$
|\omega-N_{\rm group}|\le D(277,277)=.844693751=:D_*.
$$

The three angular windows are disjoint since $2D_*<2\pi/3$. Now **any** two groups are contained in an arc of length $2\pi/3+2D_*<5G$, so every group has at least two members. Since there are seven members in all, the sizes are $2,2,3$.

In the group of three, relative to its central normal, the middle angle satisfies $|\omega|<D_*-G=.051693751$. The two extreme angles have opposite signs and absolute values in $(2G-D_*,D_*]=(.741306249,.844693751]$.

## 3. Exact interval certificate

Run the following command in this directory with Python 3, the local companion [gap.py](gap.py), and the standard library. The checker first verifies the angular exclusions and the threshold for the central triangle.

~~~sh
python ringspan.py
~~~

The checker uses fixed-point integers in units $1/S=10^{-9}$ throughout. Its cap table is computed directly from the vertex projections, without assuming which edge of an outer triangle points toward $I$.

In the notation of the angular separation lemma, the normal direction nearest the piece's radial direction has azimuth $N$. Its own frame has vertices $(\ell,z\pm1/2),(\ell-H,z)$ and center $(\ell-h,z)$. The corrected angle is $\omega=N+f(z)$ with

$$
f(z)=z(.86+.4|z|+.4z^2),\qquad |z|\le.595,\qquad
\max\left(.398,\frac{.5+|z|}{\sqrt3}\right)
\le \ell\le\sqrt{1.2634^2-(.5+|z|)^2}.
$$

In the cap frame $x\ge k>0$, the center has positive first coordinate. Thus $N$ has a lift with $|N|<5\pi/6<2.620$. The necessary cap bound from the three vertex projections is

$$
k\le\ell\cos N-z\sin N-\max(H\cos N,|\sin N|/2). \tag{2}
$$

The checker splits $N$ into intervals of width $.002$ and $z$ into intervals of width $.001$, including the endpoints. On each rectangle it bounds the right side of (2) from above using the minimum possible $|z|$ in the bounds on $\ell$, interval products, and lower bounds for the two terms in the maximum. If the resulting upper bound is $m$, it records the upper bound on $N+f(z)$ in bin $\min(398,\lfloor1000m\rfloor)$, omitting bins below 70. A descending maximum then covers all weaker cap requirements. Reflection sends $(N,z)$ to $(-N,-z)$, so the same bounds apply to the negative excursion.

For the second calculation, $K_{a/1000,b/1000}$ is increasing on $[0,\pi/3]$ for $a\ge b>0$. Its derivative has the sign of $(2a+b)/\sqrt3-b\tan u\ge0$. On each interval of width $.003$ for $u$, one uses the support at the left endpoint rounded down and the excursion at the right endpoint rounded up. Any lower cap bin at least 398 is impossible. In enumerating $(b,c)$ the checker discards only impossible bins, using $a\le1000A<398$ and $a+b+c\le1000H$.

All trigonometric enclosures use the degree-30 Taylor polynomials at the midpoint rounded down in fixed-point units, with absolute argument at most 3. The total error allowance is the larger distance to the interval endpoints plus 17 units. This covers the Lipschitz variation, at most 15 rounded-down nonconstant terms and a Taylor remainder bounded by $3^{31}/31!<1/S$. The constants for $H$ are checked by integer squaring. The angle bounds use $3.14<\pi<22/7$.

The output, with angles printed as scaled integers, is

~~~text
Verified. Angle exclusions, projection exclusions, splits: 14748 31611 46358
Verified exclusion of a central largest side level >= .398.
Cap upper bound at .070: 1112617399
One excursion with all levels >= .277: 844693751
Pairs of bins, largest sum, maximizing bins: 9293 1852339464 (397, 229, 238)
Enlarged span bound, 5G: 3948339464 3965000000
Verified that the two smaller groups together have at most five pieces.
~~~

These are upper enclosures. The displayed maximizing bins describe the finite interval computation and do not assert attainment by a packing.
