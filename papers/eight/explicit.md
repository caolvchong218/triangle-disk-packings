# An exact realization of the Morandi arrangement

Write $H=\sqrt3/2$. Let $x$ be the unique positive root of $18x^3+5x^2+8x-4=0$ and set

$$
d=Hx,\qquad L=\sqrt{1+d^2},\qquad b=H+d,\qquad R=\sqrt{b^2+1/4}.
$$

The cubic is strictly increasing on $[0,\infty)$ and changes sign between $.33968$ and $.33970$. In particular $.29417<d<.29419$ and $1.042<L<1.043$. Squaring the following positive quantities and substituting $d=Hx$ gives the cubic equation again, so

$$
(H-d)L=d(\sqrt3+d). \tag{1}
$$

With $\gamma=30^\circ-\arctan d$, we have $\cos\gamma=(H+d/2)/L$. Thus (1) is precisely $2d\cos\gamma=H-d$, the identity used in the [equality proof](chain.md).

## Coordinates

Write $J(X,Y)=(-Y,X)$ and $F(X,Y)=(-X,Y)$. The upper vertices and central apex are

$$
 P=(0,d),\quad M=(1/2,d),\quad T=(1/2,b),\quad E=(1,d),\quad A=(0,d-H).
$$

For the right lower pair use the orthonormal frame $n=(1,-d)/L$, $e=Jn=(d,1)/L$. Set

$$
 Q=dn,\quad B_-=bn-e/2,\quad B_+=bn+e/2,\quad D=Q-e=(0,-L).
$$

The numbering follows the [Packing Arena coordinate certificate](https://github.com/Darkstorme697/PackingArena-Verify/blob/0543a2a6c79e78a96f5ec66b5d7b75659a24642d/data/records/triincir/8.json) after rotating the fifth piece to point down. We reconstruct the exact contacts here.

| Piece | Vertices | Role |
|---|---|---|
| 1 | $Q,B_-,D$ | right wing |
| 2 | $FQ,FB_-,D$ | left wing |
| 3 | $FQ,FB_-,FB_+$ | left core |
| 4 | $Q,B_-,B_+$ | right core |
| 5 | $A,M,FM$ | central |
| 6 | $P,T,FT$ | top core |
| 7 | $P,T,E$ | top right wing |
| 8 | $P,FT,FE$ | top left wing |

To discover the parameter, start with the rhombus on the lower right. Its outer edge is a unit chord with outward radial direction $n$, so its inner vertex $Q$ has distance $d=\sqrt{R^2-1/4}-H$ from the origin. The horizontal coordinate of $Q-e$ vanishes by the symmetry of the proposed picture. This gives the displayed $n,e$. The right edge of piece 5 has unit normal $m=(H,-1/2)$. The contact $m\cdot Q=(H-d)/2$ gives (1). The lower-bound argument allows arbitrary packings, including ones without symmetry.

## Feasibility

The coordinate differences give unit edge lengths by $H^2+1/4=1$. We have $Q+B_-=D+B_+$, and the two right lower pieces divide this rhombus along $QB_-$. The six distinct points $T,FT,B_\pm,FB_\pm$ are on the circle. All other vertices lie strictly inside, using $\|D\|=\|E\|=L<R$, $\|Q\|=\|P\|=d$, $\|M\|^2=d^2+1/4$, and $\|A\|=H-d$.

The upper pieces divide the trapezoid $FE,E,T,FT$ along $PT$ and $P\,F(T)$. This trapezoid lies in $y\ge d$, and piece 5 lies in $y\le d$. The right lower rhombus is in $X\ge0$, meeting $X=0$ only at $D$, and lies strictly below $y=d$. Indeed $(B_+)_y=(1/2-bd)/L<d$ and the other vertices are lower. Its reflection has the reversed horizontal inequality. Finally put

$$
 c=m\cdot n=(H+d/2)/L,\qquad s=-m\cdot e=(1/2-Hd)/L,\qquad m\cdot Q=(H-d)/2>0.
$$

We have $s>0$ and $Hc>s/2$. The offsets from $Q$ of $D,B_-,B_+$ have strictly positive projections $s,Hc+s/2,Hc-s/2$ on $m$. Thus the side through $Q$ separates piece 5 from the right rhombus. Reflection treats the left rhombus. Since $0<Q_x<1/2$, the contact lies in the relative interior of the side.

## Radius

For $y=R^2=1+3x/2+3x^2/4$, reduction of the cubic by this quadratic relation gives

$$
 x=(62y-56)/(36y+69),\qquad 432y^3-853y^2+536y-439=0.
$$

The latter polynomial is strictly increasing on $[1,\infty)$, is negative at $1$ and has no root modulo $13$. Hence it is irreducible over $\mathbb Q$. The norm of $y$ in the resulting cubic field is $439/432$, which is not a rational square. Thus $y$ cannot be a square in that field, and $R$ has degree six.

The [exact checker](explicit_check.py) works in $\mathbb Q(x,H)$. It verifies the identities, the radius digits, all edges and disk constraints, and all 28 separation tests. For a nonzero element it uses rational isolating intervals for $x,H$ and fails if the sign cannot be resolved.
