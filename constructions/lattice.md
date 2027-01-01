# Large packings from a translated triangular lattice

Let $R_n$ denote the least radius for packing $n$ equilateral triangles of side one with disjoint interiors. The constructions here give explicit **upper bounds**. The search does not establish optimality, even among translated lattices.

## Three exact constructions

| $n$ | Center indices $(A,B,D)$ | Exact $R^2$ | $R$ rounded | Radius at lattice origin | Area lower bound |
|---:|---:|---:|---:|---:|---:|
| 1,001 | $(17,17,60)$ | $177289/1200$ | 12.154868709013 | $\sqrt{148}$ | 11.746065557424 |
| 2,027 | $(190,128,571)$ | $95732437/326041$ | 17.135368523391 | $\sqrt{300}$ | 16.714841242291 |
| 10,000 | $(257,104,1593)$ | $1193526061/845883$ | 37.563046229189 | $\sqrt{1413}$ | 37.125762464285 |

Use the lattice basis $e_1=(1,0)$ and $e_2=(1/2,\sqrt3/2)$. Relative to a disk centered at the origin, the point of integer indices $(i,j)$ is

$$
P_{ij}=\frac{Di-A}{D}e_1+\frac{Dj-B}{D}e_2
=\left(\frac{2Di+Dj-2A-B}{2D},\frac{\sqrt3(Dj-B)}{2D}\right).
$$

Equivalently keep the lattice fixed and put the center at $(Ae_1+Be_2)/D$. For each $(i,j)\in\mathbb Z^2$, the two possible faces are

$$
\begin{aligned}
T_{ij0}&=[P_{ij},P_{i+1,j},P_{i,j+1}],\\
T_{ij1}&=[P_{i+1,j+1},P_{i+1,j},P_{i,j+1}].
\end{aligned}
$$

Here brackets denote the filled convex hull. Each lattice parallelogram is divided along its unit diagonal, so all these triangles have unit sides and pairwise disjoint interiors. **Take every face whose three vertices satisfy**

$$
Q(Di-A,Dj-B)\le M,\qquad Q(x,y)=x^2+xy+y^2,\qquad M=D^2 R^2.
$$

Apply the inequality with each vertex's own indices. It tests exactly whether the full face lies in the disk, by convexity. The following integer data determine the entire selections without any rounding.

| $n$ | $M$ | Faces with all three values $<M$ | Faces with all three values $\le M$ | Vertex indices on the circle used by the faces |
|---:|---:|---:|---:|---|
| 1,001 | 531867 | 993 | 1,001 | $(-13,3),(-4,14),(3,-13),(14,-4)$ |
| 2,027 | 95732437 | 2,021 | 2,027 | $(-9,20),(-3,-15),(14,-19)$ |
| 10,000 | 3580578183 | 9,994 | 10,000 | $(-38,37),(-34,-6),(40,-5)$ |

### Verifying the counts

For a row $j$, put $y=Dj-B$. If $3y^2>4M$ the row is empty. Otherwise set $w=\lfloor\sqrt{4M-3y^2}\rfloor$. Completing the square gives the inclusive interval of allowed first indices

$$
L_j=\left\lceil\frac{2A-y-w}{2D}\right\rceil,\qquad
U_j=\left\lfloor\frac{2A-y+w}{2D}\right\rfloor.
$$

In the strip from $j$ to $j+1$, the possible base indices $i$ are the integers in the following intervals.

| Kind | Lower endpoint | Upper endpoint |
|---:|---|---|
| 0 | $\max(L_j,L_{j+1})$ | $\min(U_j-1,U_{j+1})$ |
| 1 | $\max(L_j-1,L_{j+1})$ | $\min(U_j-1,U_{j+1}-1)$ |

An interval $[l,u]$ contributes $\max(0,u-l+1)$ faces. Sum these numbers over the finitely many adjacent rows with $3y^2\le 4M$, and use $M-1$ in place of $M$ for the strict count. This takes $O(\sqrt n)$ row operations for these radii, independently of the number of printed digits in the radius.

The companion [lattice.py](lattice.py) performs this integer check with the Python standard library. From its directory run any of the following commands.

~~~sh
python lattice.py
python lattice.py --check-full
python lattice.py --emit 2027
python lattice.py --search
~~~

The second command additionally ranks the faces by directly testing their three vertices over a larger finite window. The third prints all indices as CSV to standard output, with one row per triangle after the header. It also accepts 1001 and 10000. The last command runs the optional NumPy search.

### Finding the translations

The search works in the symmetry triangle $0\le v\le u$, $2u+v\le1$, for a center $ue_1+ve_2$. For a fixed center, rank all faces by their farthest vertex distance. The $n$-th distance is a feasible radius. That radius is 1-Lipschitz in the center, since every vertex distance changes by at most the displacement and the same bound passes to a maximum and an order statistic.

All centers in the symmetry triangle lie within $1/\sqrt3$ of the lattice origin. A face more than $1.2$ away from the original cutoff in radius therefore stays on the same side of the cutoff throughout this triangle. The search keeps a narrow band of active faces and the count below it. Starting with denominator 96, each refinement doubles the denominator and explores mesh cells near the current best value. Rounding the two lattice coordinates down at denominator $d$ moves the center less than $2/d$. This gives a pruning margin for the coarse mesh.

After 15 refinements, the search tries midpoints and circumcenters of lattice vertices near the best circle. The bisector between indices $(i,j)$ and $(i',j')$ has the equation

$$
(2\Delta i+\Delta j)u+(\Delta i+2\Delta j)v=Q(i,j)-Q(i',j'),
$$

where $\Delta i=i-i'$ and $\Delta j=j-j'$. Two independent bisectors thus give rational center coordinates in the lattice basis. The final certificate check uses only the specified integers and works independently of the search.

## A bound for every positive integer $n$

The area of a unit triangle is $K=\sqrt3/4$. The area bound gives $R_n\ge r_n:=\sqrt{nK/\pi}$. For a direct upper bound, take the elementary lattice faces that meet the disk of radius $r_n$. Their union covers that disk, so at least $n$ faces occur. Each face has diameter one, hence lies inside the concentric disk of radius $r_n+1$. Any $n$ of them suffice. Thus

$$
\boxed{\displaystyle R_n=\sqrt{\frac{n\sqrt3}{4\pi}}+O(1).}
$$

### A smaller additive term by averaging translations

For each integer $n\ge 2$, the same lattice gives

$$
\boxed{\displaystyle
 r_n\le R_n\le \frac{3+\sqrt{9+\pi\sqrt3(n-2)}}{2\pi}
 =r_n+\frac{3}{2\pi}+O(n^{-1/2}).}
$$

For a triangle of fixed orientation, let $E(R)$ be the area available to its centroid when its three vertices must lie in a disk of radius $R$. This region is the intersection of three radius-$R$ disks whose centers form a unit equilateral triangle. Both face orientations have the same available area. Translate the whole tiling uniformly over a fundamental parallelogram of area $2K$. In each orientation the centroids form a translate of the lattice, so the expected number of eligible faces in that orientation is $E(R)/(2K)$. To see this, integrate the sum of the centroid indicators over the parallelogram and use its lattice translates to partition the plane. Thus at least one translation admits at least $E(R)/K$ faces.

For $R\ge1/\sqrt3$ put $h=\sqrt{R^2-1/4}$ and use radians. The triangle of intersection corners has circumradius $h-1/(2\sqrt3)$. Each corner lies on the perpendicular bisector of two disk centers, at distance $h$ from their midpoint toward the third center. On each boundary circle the arc in both other disks has angle

$$
\beta=2\arccos(1/(2R))-\pi/3=2\pi/3-2\arcsin(1/(2R)).
$$

Indeed the two directions toward the other centers differ by $\pi/3$, and each of the two disks cuts out directions within $\arccos(1/(2R))$ of its center. Adding the corner triangle and the three circular segments gives

$$
\begin{aligned}
E(R)&=\frac{3\sqrt3}{4}\left(h-\frac{1}{2\sqrt3}\right)^2
       +\frac{3R^2}{2}(\beta-\sin\beta)\\
    &=\pi R^2-3R^2\arcsin(1/(2R))-\frac32h+K\\
    &> \pi R^2-3R+K.
\end{aligned}
$$

For the last inequality use $\arcsin x+x\sqrt{1-x^2}<2x$ at $x=1/(2R)$. The left side vanishes at zero and has derivative $2\sqrt{1-x^2}<2$ for $0<x<1$. The positive root of $\pi R^2-3R+K=(n-1)K$ is at least $3/\pi>1/\sqrt3$. At that radius the expected count is strictly greater than $n-1$. Since the count is an integer, some translate fits at least $n$ triangles.
