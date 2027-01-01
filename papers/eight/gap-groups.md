# The seven outer triangles when all three central levels are small

Assume eight closed unit equilateral triangles have disjoint interiors in a closed disk of radius $R\le R_*=1.2634$. Write $H=\sqrt3/2$, $r_0=H/3$, $d=\sqrt{R^2-1/4}-H$. Take the origin at the center of the disk. By the [central-triangle lemma](gap.md) one triangle $I$ contains the origin in its interior. Denote the levels of its three outward sides by $S_1,S_2,S_3$, with normals in cyclic order.

**Hypothesis for this note.** Each $S_i\le d$. In particular $d\ge H/3$. The [preceding reduction](ringspan.md) proves this hypothesis.

**Conclusion.** Each of the three central normals has a group consisting of one core and either one or two wings. The group sizes are $3,2,2$ in some cyclic order. There is a pair of consecutive groups whose cores enclose two wings, one from each group. The core of the three-piece group has assigned angle within $0.043$ radians of its central normal. The result applies to all valid choices of the separating sides used for the assignments below.

We use radians, with a degree sign for angles specified in degrees. The assigned angle $\omega=N+f(z)$ from [gap.md](gap.md) satisfies the pairwise spacing bound

$$
\operatorname{dist}(\omega_i,\omega_j)>G=0.793,\qquad
f(z)=z(0.86+0.4|z|+0.4z^2).
$$

All decimals in the inequalities are rational bounds.

## 1. Assigning the outer triangles

The central levels sum to $H$ by the area formula. Since $d<0.2943$ and $H-2d>0.2775$ (check at $R_*$ by squaring), each level satisfies

$$
s_0=0.2775<S_i<0.2943 .
$$

For each outer piece choose a weak separator along a side of one of the two triangles, with unit normal pointing from $I$ toward the piece. If $I$ supplies the side, assign the piece to that side's group. If the piece supplies it, assign it to the nearest central normal, initially allowing a tie. Work in the frame with that central normal at angle zero. Write $e(\theta)=(\cos\theta,\sin\theta)$ and $J e(\theta)=e(\theta+90^\circ)$.

If $I$ supplies the separating side, every vertex of the assigned piece has horizontal coordinate at least $S_i$. Choose one with smallest horizontal coordinate, called $P$. The other vertices are $P+e(\beta\pm30^\circ)$ with $|\beta|\le60^\circ$. The maximum horizontal coordinate is $P_x+\cos(30^\circ-|\beta|)$, giving

$$
\cos(30^\circ-|\beta|)\le R_*-s_0<\cos9^\circ .
$$

Thus $|\beta|<21^\circ$ or $|\beta|>39^\circ$. In the first case call the piece a **core**. In the second call it a **wing**. For the wing put $\alpha=\beta-\operatorname{sgn}(\beta)60^\circ$. Its coordinates in the orthonormal frame $(e(\alpha),Je(\alpha))$ have the form

$$
E^\pm=(k,t\pm1/2),\qquad F=(k+H,t),\qquad |\alpha|<21^\circ. \tag{1}
$$

In these coordinates the condition on the two inner endpoints gives

$$
k\cos\alpha-t\sin\alpha-\tfrac12|\sin\alpha|\ge S_i. \tag{2}
$$

If the outer piece supplies the separator, let its inward-facing side have outward normal $-e(\alpha)$ in the group's frame, $|\alpha|\le60^\circ$. It has form (1) except that the angle bound still needs proof. Call this piece a wing as well. If $S_j$ is the next central level in the direction of the turn and $S_l$ the third, the central support in direction $e(\alpha)$ is attained at the vertex shared by the first two central sides. Thus

$$
k\ge S_i\cos\alpha+\frac{2S_j+S_i}{\sqrt3}|\sin\alpha|
\ge S_i\cos\alpha+0.489|\sin\alpha|. \tag{3}
$$

Indeed $(2S_j+S_i)/\sqrt3=1/2+(S_j-S_l)/\sqrt3>0.490$. The expression $s_0\cos u+0.489\sin u$ is concave on $[21^\circ,60^\circ]$ and exceeds $0.398$ at both endpoints. But $k\le R_*-H<0.398$ by the vertex $F$. Hence $|\alpha|<21^\circ$ and the nearest central normal is unique in this case.

## 2. The core angle

For a core express $P$ in the frame $(e(\beta),Je(\beta))$ as $(u,z)$. The other vertices are $(u+H,z\pm1/2)$. Thus

$$
s_0<P_x=u\cos\beta-z\sin\beta,\qquad
u\le \sqrt{R^2-(1/2+|z|)^2}-H
\le d-0.43|z|-0.39z^2 .
$$

The last bound follows by Taylor's theorem at $|z|=0$. The magnitude of the first derivative there is at least $1/(2\sqrt{R_*^2-1/4})>0.43$ and the second derivative is at most $-1/R_*<-0.78$. The endpoint follows by continuity. Since $0.43\cos\beta>|\sin\beta|$ and $0.39\cos\beta>0.36$,

$$
s_0<d\cos\beta-0.36z^2 .
$$

Consequently $|z|<0.22$ and $|\beta|<20^\circ$ (use $0.2943\cos20^\circ<0.2775$). We also have $u>0.19$. The center has coordinates $(u+2r_0,z)$ in the rotated frame, so the closest outward side normal to its radial direction is $N=\beta$. Its assigned angle, expressed relative to the group normal, is $\omega=\beta+f(z)$. If $\beta$ and $z$ have opposite signs, $|\omega|\le\max(|\beta|,|f(z)|)<0.39$. Otherwise $s_0<u\cos\beta\le d-0.43|z|$ implies $|z|<0.04$, so again

$$
|\omega|<0.39 . \tag{4}
$$

## 3. Bounds for wings

We use the following two interval estimates. Details of the exhaustive check are given below.

* For every wing, $0.27<k<0.398$ and $|t|<0.55$. When $t>0$, the assigned angle relative to the group normal satisfies $0<\omega<M=0.836$. When $t<0$ the reflected bound is $-M<\omega<0$. At $t=0$ either choice of the tied outward normal is allowed. The choice $N=\alpha+60^\circ$ gives the positive bound and the other gives the negative bound.
* If two disjoint-interior wings occur in one group, then one has $\omega<-m$ and the other has $\omega>m$, where $m=0.558$.

For the first estimate, with $k>0.27$, $|t|<0.55$ and center $(k+r_0,t)$ in the wing's frame, the nearest outward normal has angle $N=\alpha+60^\circ$ when $t>0$ and $N=\alpha-60^\circ$ when $t<0$. At $t=0$ the two choices tie. For the positive branch the formula is

$$
\omega=\alpha+\pi/3+f(t/2-Hk-1/4). \tag{5}
$$

This follows by computing the perpendicular component of the center with respect to $N$, using $Hr_0=1/4$. The negative branch follows by reflection.

For the second estimate the inward-facing side of either wing cannot separate the pair. Its supporting level is $-k_i>-0.398$. The projection of the other's vertex $F$ on this outward normal is at most

$$
-(H+0.27)\cos42^\circ+0.55\sin42^\circ<-0.47.
$$

By reflecting and interchanging the wings we can therefore take the separating side to have outward normal $e(\alpha_i+60^\circ)$. Projecting the other wing's $E^-$ onto it gives the necessary inequality

$$
k_i/2+H(1/2+t_i)
\le k_j\cos D+(t_j-1/2)\sin D,\qquad D=\pi/3+\alpha_i-\alpha_j. \tag{6}
$$

### Exact interval check

The accompanying [gap_groups.py](gap_groups.py) imports the integer interval routines from [gap.py](gap.py). It uses $3.14159<\pi<3.14160$ and begins with $|\alpha|\le0.367$, $|t|\le R_*$, where the latter follows from $F$. The two alternatives (2) and (3) imply

$$
\begin{aligned}
k&\ge\min\left\{
\frac{s_0+|\sin\alpha|/2+t\sin\alpha}{\cos\alpha},
\ s_0\cos\alpha+0.489|\sin\alpha|\right\},\\
k&\le\sqrt{R_*^2-t^2}-H .
\end{aligned} \tag{7}
$$

For each box in $(\alpha,t)$ the program encloses $k$ by (7), using interval bounds for the two lower estimates separately before taking their minimum. An empty $k$ interval excludes the box. The one-wing check uses reflection to take $t\ge0$, and tests $k>0.27$, $t<0.55$ and (5) in that order. The two-wing check uses four variables $(\alpha_i,t_i,\alpha_j,t_j)$ with $|t_i|,|t_j|\le0.55$. It excludes boxes with inconsistent bounds in (7) or impossible projection inequality (6). In every remaining terminal box it verifies $t_i<0<t_j$ and checks both lower bounds on $|\omega|$ using (5) and reflection. The intermediate argument $D$ in (6) lies inside the range of the trigonometric routine in [gap.py](gap.py).

Each unresolved box is split along a longest coordinate into two closed boxes, terminating with an exception if a box can no longer be split. All operations are outward integer bounds as in [gap.md](gap.md). The checker uses the coarser bound $\cos\alpha\ge0.9$ when convenient, justified by $1-0.367^2/2>0.9$. Run `python -B papers/eight/gap_groups.py` from the project root. The counts are

```text
One wing. Exclusions, successes: 963 514
Two wings. Exclusions, failed projections, successes: 17828 22464 98828
```

## 4. The only possible group sizes

The assignments used above place every $\omega$ within $M=0.836$ radians of its group normal. The three intervals are disjoint because $2M<2\pi/3$. They inherit the cyclic order of the central normals. Each group has at most three pieces, since $2M<3G$. At most one can be a core by (4) and $2(0.39)<G$. The two-wing estimate implies at most one wing of each sign. Therefore every triple consists of a negative wing, a core and a positive wing, in that order. In fact a wing in a group with a core cannot lie between zero and the core's assigned angle by (4) and the pair spacing.

At least one group must have three pieces, since there are seven outer triangles. Its two wings have assigned angles on either side of the group normal of absolute value greater than $2G-M=0.750$. Its core satisfies

$$
|\omega_{\rm core}|<M-G=0.043. \tag{8}
$$

Neither remaining group can have two wings. Otherwise take its wing pointing toward the triple. The gap to the facing wing in the triple would be less than

$$
2\pi/3-(2G-M)-m < G,
$$

contrary to the pair estimate. Both remaining groups thus have at most two pieces. The total of seven forces both to be pairs, each containing one core and one wing.

There are four wings, with each positive wing assigned to the boundary with the next group and each negative wing to the boundary with the previous group. As there are only three boundaries, at least one has two facing wings. The order at that boundary consists of a core, its positive wing, the next group's negative wing and that group's core. This is the required configuration. If a later equality argument shows that both of those cores have $z=0$ and $|\beta|>0.043$ radians, (8) proves that neither belongs to the triple. The two double groups then face each other.

## 5. Coordinates for a wing in a group containing a core

Every group now contains a core, so every wing has $|\omega|>G-0.39=0.403$. For a positive wing with $t\ge0$, put $b=-\alpha$ and $Q=E^-$. The vertices in the group frame are

$$
Q,\quad Q+e(90^\circ-b),\quad Q+e(30^\circ-b),\qquad |b|<21^\circ.
$$

If the wing supplies the separator against the central triangle then $Q\cdot e(-b)=k\ge S_i\cos b+0.489|\sin b|$ by (3). If the central triangle supplies it, both inner endpoints have first coordinate at least $S_i$.

Thus $q=k\in(.27,.398)$ and the coordinate of $Q$ along $e(90^\circ-b)$ is $t-1/2\ge-1/2$. These facts hold also at a tie with $t=0$. The [last step](chain.md) calls this tilt $a$ instead of $b$.
