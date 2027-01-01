# A large central side can have at most one assigned triangle

We use unit side length, $H=\sqrt3/2$, and a **reference** container radius
$1.26335\le R\le1.2634$. Any smaller packing may be placed in this disk.
Put $d=\sqrt{R^2-1/4}-H$. All angular arguments below are in degrees unless indicated otherwise.

Suppose a central triangle $I$ contains the origin in its interior. Its three positive outward side levels sum to $H$ by the area formula. Rotate so that a largest level $a$ has outward normal $(1,0)$. Write $e(t)=(\cos t,\sin t)$.

**Lemma.** Suppose $a>d$. Among the other triangles in the disk, at most one can satisfy either of the following two conditions.

1. The whole triangle lies in the cap $x\ge a$.
2. The triangle has an inner side with outward normal $-e(\delta)$, $|\delta|\le60^\circ$, and lies in the half-plane $e(\delta)\cdot X\ge k$ bounded by that side, with $k\ge h_I(e(\delta))$. Here $h_I$ is the support function of $I$.

These include both ways of separating an assigned piece from $I$. A triangle satisfying both conditions may use either description.

We will show that none of the three side normals of either of two such pieces can supply a weak separator. We use the standard polygon separating-axis test, valid up to and including boundary contact. Equivalently an edge of the difference polygon whose outward half-plane contains the origin gives a separating side, since its exposed face is a difference of two exposed faces and at least one must be an edge.

## 1. Pieces in the cap

Take a leftmost vertex $P=(x_0,y_0)$. The other two vertices are $P+e(\tau\pm30^\circ)$ with $|\tau|\le60^\circ$. Let $\alpha=\arcsin(1/(2R))$, so $23^\circ<\alpha<24^\circ$.

If $|\tau|\le\alpha$, resolve $P$ in the orthonormal frame with first axis $e(\tau)$, writing $P=u e(\tau)+z e(\tau+90^\circ)$. The two vertices other than $P$ have coordinates $(u+H,z\pm1/2)$. Therefore

$$
u\le\sqrt{R^2-(1/2+|z|)^2}-H
\le d-|z|\tan\alpha
$$

by concavity and the tangent at $|z|=0$. This gives $x_0\le d\cos\tau\le d$, impossible. For $|\tau|\ge\alpha$, the farther-right vertex gives

$$
\cos(30^\circ-|\tau|)\le R-x_0<R-d<\cos14^\circ .
$$

As $\alpha>23^\circ$, this forces $|\tau|>44^\circ$.

Consequently, with $|b|<16^\circ$, the piece has two inner endpoints $E^\pm$ and an outer vertex $F$ given by

$$
E^\pm=(l\pm\tfrac12\sin b,w\pm\tfrac12\cos b),\qquad
F=(l+H\cos b,w-H\sin b).
$$

For $\tau>0$ take $b=60^\circ-\tau$ and for $\tau<0$ take $b=-60^\circ-\tau$. Thus $x_0=l-|\sin b|/2>d$ and $F_x=x_0+\cos(30^\circ-|b|)$. The three outward side normals have angles $180^\circ-b$ and $\pm60^\circ-b$.

Write $Y(X)=\sqrt{R^2-X^2}$. At $X=d+\cos(30^\circ-|b|)$ one has $Y(X)\le\sin(30^\circ-|b|)$ by squaring and using $R^2=1+2Hd+d^2$. On $H+d\le X\le R$ the graph decreases with slope at most $-2(H+d)$, with continuity at $R$. Hence

$$
|F_y|\le \sin(30^\circ-|b|)-2(H+d)(x_0-d).
$$

In particular $F_x>H+d$, $|F_y|<1/2$, and $x_0\le R-H$. Since
$E^\pm_y=F_y+H\sin b\pm\tfrac12\cos b$, the bound implies

$$
 E^-_y<-\sqrt3(E^-_x-d),\qquad E^+_y>\sqrt3(E^+_x-d). \tag{1}
$$

For example $E^-_x=x_0+\max(0,-\sin b)$ and
$E^-_y\le-2H\max(0,-\sin b)-2(H+d)(x_0-d)$. The other inequality follows by reflection.

## 2. Pieces whose own inner side separates

Set $u=|\delta|$. Let $b_0$ be the level of the adjacent side of $I$ toward which the normal has turned. On the sector between the two central normals their common vertex attains the support. Since $a$ is largest, $b_0\ge H-2a$, and

$$
 k\ \ge\ h_I(e(\delta))=a\cos u+\frac{2b_0+a}{\sqrt3}\sin u
 \ \ge\ a\cos u+(1-\sqrt3 a)\sin u. \tag{2}
$$

In fact $h_I(e(\delta))\ge a$ because $\sin(120^\circ-u)\ge H$ on this sector up to its midpoint and $b_0>0$. Since the outer vertex projects to $k+H$, we have $k\le R-H<.398$. Thus if this type occurs, $a<.398$. The last expression in (2) is positive and concave in $u$ on $[0,60^\circ]$. At $60^\circ$ it is $H-a>.468$ and at $14^\circ$ it is at least $d\cos14^\circ+(1-\sqrt3 d)\sin14^\circ>.40$. Therefore $u<14^\circ$.

Use coordinates rotated by $\delta$. Then the inner endpoints and outer vertex are

$$
 E^\pm=(k,z\pm1/2),\qquad F=(k+H,z),\qquad
 |z|\le Y(k+H)<1/2.
$$

The normal angles in the original frame are $180^\circ+\delta$ and $\pm60^\circ+\delta$. One of the endpoints has original first coordinate at most $k\cos\delta\le R-H$, since the inner side contains $(k,0)$ in its rotated frame.

Let $P_*=(d,0)$ in the original frame. The endpoint displacements from $P_*$ in the rotated frame are

$$
(t,z\pm\tfrac12+d\sin\delta),\qquad
t=k-d\cos u,\qquad \Delta=k-d=t-d(1-\cos u).
$$

Since $u<14^\circ<30^\circ$ and $a>d$, (2) gives $t>(1-\sqrt3d)\sin u>.486\sin u$ for $u>0$, and $t>0$ also holds for $u=0$. We bound the absolute vertical separation from the horizontal line through $P_*$.

* For $0\le u\le8^\circ$, the tangent bound gives $1/2-Y(k+H)\ge2(H+d)\Delta>2.32\Delta$. By $1-\cos u=\sin u\tan(u/2)$ this yields

  $$
  \tfrac12-Y(k+H)-d\sin u
  \ge\left(2.32-\frac{.295(1+2.32\tan4^\circ)}{.486}\right)t
  >1.60t>\cot36^\circ\,t .
  $$

* For $8^\circ\le u<14^\circ$, (2) gives $k>d\cos8^\circ+(1-\sqrt3d)\sin8^\circ>.359$, because $d\cos u+(1-\sqrt3d)\sin u$ increases on this interval. Consequently $Y(k+H)<.31$. Now

  $$
  \tfrac12-Y(k+H)=
  \frac{2(H+d)+\Delta}{1/2+Y(k+H)}\Delta>2.85\Delta .
  $$

  Thus

  $$
  \tfrac12-Y(k+H)-d\sin u
  \ge\left(2.85-\frac{.295(1+2.85\tan7^\circ)}{.486}\right)t
  >2t>\cot30^\circ\,t .
  $$

In both cases $E^+$ is above and $E^-$ below the horizontal line through $P_*$ in this rotated frame.

## 3. No separating side

Consider any unit normal making angle $\eta$ with the positive horizontal direction in the original frame, $44^\circ\le|\eta|\le76^\circ$. Every piece in the cap has endpoint projections strictly bracketing the projection of $P_*$ by (1). For the other type the absolute angle in its local frame lies between $36^\circ$ and $84^\circ$ if $u\le8^\circ$, or between $30^\circ$ and $90^\circ$ if $8^\circ\le u<14^\circ$. The preceding two estimates give the same strict bracketing in each case. Thus for either type of piece, and for all possible non-inner side normals of either member of a pair, the two projection intervals have an interior point in common.

It remains to exclude the inner side of a member. Its outward normal makes angle at most $16^\circ$ with the negative horizontal direction. The owner has a vertex of original first coordinate at most $R-H<.398$, so its support is at least

$$
-.398-1.264\sin16^\circ>-.75 .
$$

The other member has an outer vertex whose coordinates, in the original frame or one rotated by at most $14^\circ$, have first coordinate at least $H+d>1.16$ and second coordinate of absolute value at most $1/2$. Its projection on the proposed outward normal is at most

$$
-1.16\cos30^\circ+\tfrac12\sin30^\circ<-.754 .
$$

So this side cannot separate either. This exhausts all possible separating sides and proves the lemma. The estimates are also checked in [extra_bounds.py](extra_bounds.py).

### Numerical margins

All decimal bounds here are rational. Squaring gives $.86602<H<.86603$, $1.1601<H+d<1.1603$, $.2941<d<.2943$ and $1-\sqrt3d>.490$. The following bounds suffice for the smaller trigonometric comparisons.

$$
\begin{gathered}
\cos8^\circ>.9902,\quad \sin8^\circ>.1391,\quad
\cos14^\circ>.9702,\quad \sin14^\circ>.2418,\\
\tan4^\circ<.070,\quad \tan7^\circ<.123,\quad
\sin16^\circ<.276,\quad
\sin23^\circ<.391<.395<1/(2R)<.397<.406<\sin24^\circ .
\end{gathered}
$$

For example use $3.14159<\pi<3.14160$ with alternating sine and cosine bounds through degrees 5 and 6, respectively. For $\cot36^\circ<1.60$ it suffices to use $\sin36^\circ>.58$ and $\cos36^\circ<.82$. All estimates use the reference radius even if the original packing is strictly smaller.
