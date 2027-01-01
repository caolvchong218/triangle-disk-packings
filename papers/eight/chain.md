# The sharp four-piece inequality

Use the exact candidate radius $R$, $H=\sqrt3/2$, $d=\sqrt{R^2-1/4}-H$, $m=H-2d$,
and $e(t)=(\cos t,\sin t)$. We assume all three side levels of the central triangle are at most $d$. Each is therefore at least $m$. We have

$$
 .29417<d<.29419,\quad .27764<m<.27770,\quad R-H<.398 .
$$

Angles are displayed in degrees, and angle differences multiplied by numbers (in Lipschitz or derivative estimates) are always in radians.

## A core and a wing on the same side

Take the central side at $x=s$, $m\le s\le d$. Define

$$
 A=\arccos(s/d)<19.4^\circ,\qquad u=d\sin A<.098,\qquad P=(s,-u).
$$

A core has a vertex $T=(X,Y)$ with $X\ge s$, and the other vertices $T+e(\beta\pm30^\circ)$ where $|\beta|\le21^\circ$.

**The core vertex lies in the closed radius-$d$ disk.** Write $T=v e(\beta)+z e(\beta+90^\circ)$. The other vertices give

$$
 v\le\sqrt{R^2-(.5+|z|)^2}-H\le d-.43|z|
$$

by concavity. Hence

$$
 m\le X\le d\cos\beta-(.43\cos\beta-|\sin\beta|)|z| .
$$

The coefficient of $|z|$ is positive, so $|\beta|\le A$. For $|\beta|\le12^\circ$ this gives $|z|<.08$, using $.43\cos12^\circ-\sin12^\circ>.212$. For $12^\circ<|\beta|\le19.4^\circ$ use $d\cos12^\circ-m<.0102$ and $.43\cos19.4^\circ-\sin19.4^\circ>.073$ to get $|z|<.14$. Thus $v>0$ by the formula for $X$, and

$$
 |T|^2\le (d-.43|z|)^2+z^2\le d^2,
$$

with equality only at $z=0$, $v=d$. In particular

$$
 |Y|\le \sqrt{d^2-X^2}\le u-2.7(X-s). \tag{1}
$$

Indeed $s/u>2.7$ when $u>0$, and when $u=0$ we have $X=s$.

Consider the positive wing in this group, as in [the wing lemma](gap-groups.md), §5. Use $a$ for its tilt. Its vertices are

$$
 Q=(x,y),\quad D=Q+e(90^\circ-a),\quad B=Q+e(30^\circ-a),\qquad |a|\le21^\circ.
$$

Writing $q=Q\cdot e(-a)$, $b=Q\cdot e(90^\circ-a)$, the inner side $QD$ has coordinate $q$ and $B$ has coordinates $(q+H,b+.5)$ in the rotated frame. The wing bounds give $.27<q<.398$ and $b+.5\ge0$. Also $q\le R-H$ from $B$. We use either of the following conditions:

* the wing is in $x\ge s$,
* or $q\ge s\cos a+.489|\sin a|$ because the inner side separates it from the central triangle. The central side endpoints have ordinates at least $.489$ and at most $-.489$ respectively, by the other two levels in $[m,d]$.

In the second case $q\ge s$, so $|b+.5|\le\sqrt{R^2-(m+H)^2}<.54$. For each inner endpoint $(x',y')$ the second condition gives

$$
 x'\cos a\ge s\cos a+.489|\sin a|+y'\sin a.
$$

Consequently $x'\ge s$ if $|y'|\le.489$. Also in the second case

$$
 x'\ge s\cos^2a-(1.04-.489\cos a)|\sin a|>.03,\qquad
 y=-q\sin a+b\cos a<.184 . \tag{2}
$$

The first bound uses $x'=q\cos a+b'\sin a$, $|b'|<1.04$. The weak bound $x'>.03$ and the implication $|y'|\le.489\Rightarrow x'\ge s$ hold in both cases.

**Position of the lower wing vertex.** We claim $Q=P+(w,v_1)$ with $w,v_1\ge0$.
The core side opposite $T$ has level $v+H>R-H$. The inner wing side cannot separate the core either. The core has a vertex at abscissa at least $s+H>1.14$ and hence with absolute ordinate below $.55$ (choose the more horizontal of its two unit edges). Its projection on $e(-a)$ is greater than $.398>q$.

Each remaining possible separating side, with the normal pointing from the core to the wing, has angle $120^\circ+\beta$ or $-120^\circ+\beta$, or $120^\circ-a$ or $-120^\circ-a$. For a positive angle the projection of every wing vertex must be at least that of $T$. For a negative angle the same holds. Equivalently we must have one of

$$
 y'\ge Y+\lambda(x'-X) \quad\text{for all wing vertices},\qquad
 y'\le Y-\lambda(x'-X) \quad\text{for all wing vertices},
$$

where $0<\lambda\le\tan51^\circ<1.24$. By (1) these imply, respectively,

$$
 y'\ge -u+\lambda(x'-s),\qquad y'\le u-\lambda(x'-s).
$$

The second option, applied to $D$, gives $D_y\le .098+1.24(.295-.03)<.489$. But
$D_y=-q\sin a+(b+1)\cos a\ge .5\cos21^\circ-.398\sin21^\circ>.324$ by the positive wing bounds. Thus $D_x\ge s$, forcing $D_y\le u<.098$, a contradiction.
The first option implies $y>-.489$. If we are in the second separation condition in (2), we also have $y<.184$. In either case $x\ge s$, and hence $y\ge-u$. This proves the claim.

**Angle cost.** The point $P+e(30^\circ-a)$ has both coordinates positive since $u<.098<\sin9^\circ$. Thus the disk condition on $B$ gives, with $h=A-a$,

$$
 d^2+1+2d\cos(30^\circ+h)\le R^2=d^2+1+2d\cos30^\circ .
$$

This forces $h\ge0$, since $9^\circ\le30^\circ+h<71^\circ$. Expanding $|B|^2$ yields

$$
 (s+\cos(30^\circ-a))w+(\sin(30^\circ-a)-u)v_1
 \le d(\cos30^\circ-\cos(30^\circ+h))\le .295\sin71^\circ\,h.
$$

It follows that

$$
 0\le w\le .31h,\qquad
 q=d\cos h+w\cos a-v_1\sin a\le d+.57h . \tag{3}
$$

Indeed the coefficient of $w$ exceeds $.2776+\cos51^\circ>.906$; for $a<0$ that of $v_1$ exceeds $.402$ so $v_1\le .70h$. Here and below $h$ multiplying a real number is measured in radians. In particular $h=0$ gives $Q=P$ and then the separating line and (1) give $-u\ge Y+\lambda(s-X)\ge-u+(2.7-\lambda)(X-s)$. Hence $T=P$, and equality in the radius-$d$ bound gives $z=0$, $v=d$, $\beta=-A$.

## Two cores with a wing of each between them

Use the previous coordinates for side $i$ and reflected coordinates for the adjacent side $j$. Thus the two $x$-axes have azimuths $0,120^\circ$, and both local $y$-axes point into the intervening sector. Suppose each side has a core and a positive wing in these coordinates. Subscripts identify the two copies of the previous parameters.

The two wings have a separating side. By reflecting and interchanging $i,j$ we may take its owner to be $i$. Its outer normal $e(60^\circ-a_i)$ cannot separate, since the support there is $q_i/2+H(b_i+1)>R-H$. Indeed $b_i\ge-.5$ and $q_i>.27$ from the positive wing bounds, so this support is at least $.27/2+H/2>.398$. Also $x_i=s_i+w_i\le R-\cos51^\circ<.635$ and $y_i\ge-.098$ for each of the two wings.

The normal $e(-60^\circ-a_i)$ cannot separate either. Its projection on $B_j$, in $j$'s reflected frame, is

$$
 -\cos a_i\,(B_j)_x-\sin a_i\,(B_j)_y
 \le -\cos21^\circ\cdot .906+\sin21^\circ\cdot .881<-.52,
$$

where $(B_j)_x\ge s_j+\cos51^\circ>.906$ and $0<(B_j)_y<.881$. This is below $H-R$.

Only the inner side is left. Testing $D_j$ gives

$$
 q_i\ge x_j\cos t+y_j\sin t+\cos(30^\circ+a_i+a_j),\qquad t=120^\circ+a_i. \tag{4}
$$

If $a_i\le-10^\circ$, the right side is at least

$$
 -.635\sin20^\circ-.098+\cos40^\circ>.398,
$$

impossible. Hence $20^\circ<b_*=30^\circ+a_i<50^\circ$, using $a_i\le A_i<19.4^\circ$. In (4) replacing $Q_j$ by $P_j$ and $a_j$ by $A_j$ can only decrease the right side. Indeed, the change in cosine obeys

$$
 \cos(b_*+a_j)-\cos(b_*+A_j)
 =2\sin(h_j/2)\sin\big(b_*+(a_j+A_j)/2\big)
 \ge .4 h_j\sin b_*.
$$

To see this, use $h_j<41^\circ$ and $2\sin(h_j/2)\ge .97h_j$. Also
$\sin(b_*-10.5^\circ)/\sin b_*\ge \sin9.5^\circ/\sin20^\circ>.47$ by monotonicity of this ratio. The loss from $w_j\cos t$ is at most $.31h_j\sin b_*$ by (3), and $v_{1,j}\sin t\ge0$. The comparison is strict if $h_j>0$.

Write $\Psi(T)=d\cos T+\sin T$. Thus (4) gives

$$
 d+.57h_i\ge q_i\ge\Psi(120^\circ+a_i+A_j)
 \ge\Psi(120^\circ+A_i+A_j)+.61 h_i ,
$$

because $\Psi'(T)=\cos T-d\sin T<-.61$ on $[110^\circ,159^\circ]$ (differentiate in radians). We conclude

$$
 \Psi(120^\circ+A_i+A_j)\le d,
$$

with equality requiring $h_i=h_j=0$. The equation $\Psi(T)=d$ on this interval has solution $T=180^\circ-2\arctan d$. Put $\gamma=30^\circ-\arctan d$. We have $A_i+A_j\ge2\gamma$.

Finally, the third level is at most $d$ and $2d\cos\gamma=H-d$ by the cubic defining $d$. Therefore

$$
 H-d\le s_i+s_j=d(\cos A_i+\cos A_j)\le 2d\cos((A_i+A_j)/2)\le2d\cos\gamma=H-d.
$$

Every inequality is an equality. Thus $A_i=A_j=\gamma$, the third level equals $d$, and the two core and wing pairs have $Q_i=T_i=P_i$, $Q_j=T_j=P_j$, $a_i=a_j=\gamma$, $\beta_i=\beta_j=-\gamma$.

## The top group

The two cores just determined have $z=0$ and nonzero offsets $\gamma>13^\circ$ from their respective central normals. By the spacing estimate for triple groups, neither belongs to a group of three. So the group of three is the remaining one, with $s=d$. Its core has $T=(d,0)$, $\beta=0$ by (1). For either wing (using reflection as necessary), $A=0$ so $a\le0$. If $a<0$, the cap condition would give $w\ge-\sin a>.31h$ from $D_x\ge d$. In the own-side case $q\ge d$, so $b+.5\le .5$, and $y\le q|\sin a|<.143$. Thus $w\ge(.489-y)|\tan a|>.31h$. Both alternatives contradict (3). Hence $a=0$ and $Q=(d,0)$ for each wing. This recovers all eight pieces.

To compare with the [explicit coordinates](explicit.md), rotate the triple normal to point straight up. The central side levels in the other two directions are equal to $(H-d)/2$, so the central triangle has vertices $(0,d-H)$ and $(\pm1/2,d)$. The two lower group normals make angles $-30^\circ$ and $210^\circ$ with the horizontal. In the right group the local positive transverse direction points clockwise, so its core points along $-30^\circ+\gamma=-\arctan d$, the direction of $n$ in the construction. Its common vertex is $dn$ and its wing runs from $dn$ to $dn-Jn$. The left group is its reflection. The top three are exactly the three pieces with common vertex $(0,d)$.

Thus every packing in the reference disk has this form. Some vertices have norm exactly $R$. Placing any putative smaller packing in the concentric reference disk would contradict this conclusion.
