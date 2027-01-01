# A central triangle is necessary for eight pieces

**Lemma.** Suppose eight closed unit equilateral triangles with pairwise disjoint interiors lie in a closed disk of radius at most $R=1.2634$. Write $H=\sqrt3/2$, $r_0=H/3$ and take the disk center as $O$. Then some triangle has **all** three outward side levels below $0.398$. Consequently its center has norm below $2(0.398-r_0)<0.219$ and $O$ is strictly interior to that triangle. No other triangle contains $O$.

The proof below uses the accompanying integer interval checker [gap.py](gap.py). We first prove an angular gap estimate for pairs. The same estimate will control the seven remaining pieces in the next steps.

## 1. Parameters

For a triangle choose the outward normal closest to the direction of its center $C$ from $O$. When $C=O$ choose any normal. Denote its azimuth by $N$ and keep tie choices fixed, reflecting the choices along with the triangles. In coordinates rotated so that $N=0$ the center and vertices are

$$
 C=(\ell-r_0,z),\qquad
 P^\pm=(\ell,z\pm1/2),\qquad A=(\ell-H,z).
$$

The chosen side level $\ell$ is the largest of the three, since each is $r_0$ plus the projection of $C$ on its outward unit normal. The center makes an angle at most $60^\circ$ with that normal. Hence $\ell\ge r_0+|C|/2$ and

$$
\frac{1/2+|z|}{\sqrt3}\le\ell\le
\sqrt{R^2-(1/2+|z|)^2},\qquad |z|\le HR-1/2<0.595. \tag{1}
$$

The lower bound uses $|z|\le\sqrt3(\ell-r_0)$ and the upper bound uses the farther endpoint $P^\pm$. Combining their squares gives the bound on $|z|$.

We prove that triangles with $\ell\ge0.398$ in such a packing have an angular spacing greater than $G=0.793>\pi/4$ radians. Define an odd increasing function and assign each triangle an angle, in radians, by

$$
f(z)=z(0.86+0.4|z|+0.4z^2),\qquad \omega=N+f(z)\pmod{2\pi}.
$$

## 2. Reduction to three scalar intervals

Two convex triangles with disjoint interiors admit weak separation along a side of one of them, by the separating-axis criterion for polygons. Here is an argument for this criterion. The origin is outside the interior of the difference polygon $U-V$, since $\operatorname{int}(U-V)=\operatorname{int}U-\operatorname{int}V$ for full-dimensional convex polygons. Thus the origin belongs to the closed exterior half-plane of at least one edge. That edge is a difference of exposed faces of $U$ and $V$, one of which must be an edge. Its normal gives the claimed separation. Every unit equilateral triangle has width at least $H$ in every direction. In fact for an unoriented axis at angle $0\le t\le30^\circ$ from the nearest side normal the width is $\cos(30^\circ-t)$. Thus a separating level $k$ between two pieces in the disk satisfies $H-R\le k\le R-H<0.398$. In particular, if both pieces have $\ell\ge0.398$, neither can supply the chosen outer side as a separator.

Suppose their assigned angles have circular distance at most $G$. By interchanging the two triangles and reflecting if necessary, take the separating side to be the one with normal $N_i+2\pi/3$. The circular distance assumption is unaffected by these operations since $f$ is odd. Put $x=z_i$, $y=z_j$ and choose the real representative $g$ of $N_j-N_i$ satisfying $|g+f(y)-f(x)|\le G$. With $D=2\pi/3-g$ this gives

$$
2\pi/3-G\le D+f(x)-f(y)\le 2\pi/3+G . \tag{2}
$$

Projection on the separating normal gives the necessary condition

$$
\begin{aligned}
S&=H(1/2+x)-\ell_i/2\\
&\le \min\big\{
\ell_j\cos D+y\sin D-|\sin D|/2,\quad
(\ell_j-H)\cos D+y\sin D
\big\}.
\end{aligned} \tag{3}
$$

The two terms are respectively the smaller projection of $P_j^+,P_j^-$ and the projection of $A_j$. The level bound also gives $S\ge H-R$.

## 3. Exhaustive interval exclusion

The checker proves that (1)–(3) cannot all hold with $\ell_i,\ell_j\ge0.398$. The initial box uses $x,y\in[-0.595,0.595]$, $D\in[-0.5,4.5]$. This covers (2) by monotonicity of $f$ and the classical bounds $3.14<\pi<22/7$. The checker enlarges the interval for the middle expression in (2) to $[1.300,2.889]$.

For an interval of $z$ write $v=1/2+\min|z|$. By (1) the checker bounds $\ell$ between $\max(0.398,v/\sqrt3)$ and $\sqrt{R^2-v^2}$. It forms a lower bound on $S$ and two upper bounds on the right of (3) by interval multiplication. If either upper bound is strictly less than the lower bound, the whole box is excluded. Any unresolved box is bisected in its longest coordinate. Both halves include their common boundary.

All computations use exact Python integers. A stored bound is in units of $10^{-9}$, except that products in (3) are kept in units of $10^{-18}$. The square-root upper bound uses the integer square root plus one unit. For trigonometric functions the program uses degree-30 Taylor polynomials about zero evaluated at the rounded-down midpoint, with each nonconstant term rounded down separately. There are at most 15 such terms per function and the Taylor remainder is bounded by $(9/2)^{31}/31!<10^{-9}$. The larger midpoint distance bounds the variation over the interval by the unit Lipschitz constants of both sine and cosine. The code checks its constant bounds directly and fails if any terminal box is unresolved.

Running `python papers/eight/gap.py` from the project root gives

```text
Verified. Angle exclusions, projection exclusions, splits: 14748 31611 46358
```

Every box is excluded, proving the pair estimate.

## 4. Consequences

Eight assigned angles separated by strictly more than $\pi/4$ cannot fit around a full turn. Some $\ell$ is thus below $0.398$. The center bound in Section 1 yields $|C|<0.219<r_0$, so $O$ lies in the open incircle. A second triangle containing $O$ would have interior points arbitrarily close to $O$, contrary to disjoint interiors. This proves the lemma.

All seven remaining triangles satisfy $\ell\ge0.398$, since each center is at distance at least $2r_0$ from the first center by disjoint open incircles. Their assigned angles therefore have successive gaps strictly between $G$ and $2\pi-6G$ radians. In particular they lie strictly between $45^\circ$ and $90^\circ$.
