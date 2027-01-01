# Review of the four-triangle argument

This review follows the five-page English manuscript *The smallest disk containing four unit equilateral triangles*, dated 1 January 2027. It concerns the argument for the radius. It does not assess publication priority.

## Verdict

I found no fatal gap in the written argument. Several steps depend on signs, equality cases or angle units that are easy to misread. The details below spell out these dependencies. The Lean proof starts with four arbitrary Cartesian triangles. It derives the projection and ordering conditions from their coordinates and disjoint interiors. Some steps use different arguments from the manuscript.

## Geometric checks and clarifications

1. **Construction (§1).** The shared edge has endpoints $P=q(H,-1/2)$ and $Q=-(1-q)(H,-1/2)$, so the origin is on that segment. For the last vertex of $B$, express $(t,v-1)$ in the orthonormal basis $(1/2,-H),(H,1/2)$. Its coordinates become $(u+H,p_*-1/2)$, proving the radius claim from (1). Shared lines only give weak separation. This is sufficient because only the open interiors must be disjoint.

2. **Separating sides (§2).** Use the difference polygon with the convention $h_{T-S}(d)=h_T(d)+h_S(-d)$. If the origin is outside its interior, an edge inequality is violated or tight at the origin. In the tight case its support is zero, which is allowed. The exposed edge is the sum of two exposed faces, at least one of which has positive length. Reversing the direction when the second triangle provides the side preserves the inequality. The reduction uses compact convex polygons with nonempty interior.

3. **The principal side (§2).** The apex bound makes the perpendicular foot internal to the chosen side, even for depth zero. Both remaining side supports are strictly positive. At $p=1/2$ neither of them can serve as a secondary separator. Ties therefore do not create a choice of arrow direction. The foot bounds the support in *every* unit direction from below by $-x$.

4. **Pair estimates (§3).** At $60°$ both principal estimates are available. On the interval below $60°$ the apex estimate $y>f(x)$ already gives $x<u$ because $f(u)=t$. Above $60°$ the endpoint estimate is $y>f(x)-x$. The step from $f(.056)-.056>t$ to $x<.056$ uses monotonicity of $f(x)-x$, which follows from convexity and $f'(0)>2.12$. At $120°$ the same endpoint argument gives $y>u$ for the principal owner. This last conclusion is used even though the arrow is defined only for smaller gaps.

5. **Turning direction (§§3–4).** For a counterclockwise short arrow, the short endpoint at the tail lies along $-e$, so the long endpoint lies along $+e$. A secondary test which overshoots the middle of a counterclockwise path by at least $2°$ therefore sees the middle triangle's long endpoint. Across a gap from $a$ to $b$ of size $g$ between $120°$ and $170°$, the test with owner $a$ turns counterclockwise from $b$ through $180°-g$. The test with owner $b$ turns clockwise from $a$. Each sees the long endpoint of a target whose arrow issues away from that gap. This explains the reversed direction at the two ends in the formalization.

6. **Cyclic coverage (§4).** A directed successive gap can exceed $180°$. Such a gap automatically satisfies every lower bound used here. All support tests in the large-gap arguments occur with the directed gap at most $170°$, where it equals the smaller angle. Two adjacent small gaps remaining after two large gaps have sum **at most** $120°$. In the equality case the principal-owner conclusion from item 4 is essential. The same-direction case uses both tests on each of two large gaps. Excluding just the test toward the shallow target would leave the other test available.

7. **Center-containing triangle (§§4–5).** In a sector the coefficients of the two side supports sum to at least one since their sum is $2\cos(60°-\delta)$ for $0°\leq\delta\leq120°$. The estimate on the side with support $c$ gives a small upper bound on $\sin\delta$. To infer $\delta<16°$, also use the sector restriction $\delta\leq120°$, excluding the other branch near $180°$. The initial extended span is less than $158°$, so the three reflected normals have an unambiguous linear order there. Reflection here means the half-turn $n\mapsto -n$, which preserves cyclic orientation.

8. **Endpoint deviations (§5).** After the span exceeds $120°$, both signed outward deviations lie strictly between $-8°$ and $8°$. If the central triangle supplies a separating side at such an endpoint, the $19°$ proximity bound identifies the correct adjacent side. Otherwise the support formula, on either side of that normal, gives the same lower bound because $\sin(120°-|\delta|)\geq H$. For an inward deviation the signed angle is nonpositive and the refined upper bound follows from nonnegative slack. For an outward deviation use $c>.75$ and the long-endpoint test as in the manuscript. Apply the tangent estimate at $-b$ only *after* establishing $b\leq y<u$. A strict contradiction at the end uses $y>0$, guaranteed by the strictly center-containing triangle.

## What the Lean theorems establish

[OptimalFour.lean](../TrianglePacking/OptimalFour.lean) contains the final statements in namespace `TrianglePacking`. The predicate `Packing T r` in [Solid.lean](../TrianglePacking/Solid.lean) requires a positive radius, unit side lengths, containment of every point of each filled triangle in the closed disk centered at the origin, and pairwise disjoint open interiors. Moving the disk center to the origin is a choice of Cartesian coordinates. The four triples of vertices can have arbitrary positions and orientations.

* `upperFour` in [UpperFour.lean](../TrianglePacking/UpperFour.lean) uses the vertex and separation certificates of [WitnessFour.lean](../TrianglePacking/WitnessFour.lean). The lemma `packing_of_certificates` extends the vertex bounds to the filled triangles and allows common boundary points.
* `lowerFour` starts with any `Packing T r` for $T:\mathrm{Fin}\;4\to\mathrm{Tri}$. Assuming $r<R_4$, it constructs either four exterior poses or a central pose and three exterior ones. The two branches end in `exclude_ring` and `exclude_center`, respectively.
* `optimalFour` combines existence and the lower bound into `IsLeast {r : ℝ | ∃ T : Fin 4 → Tri, Packing T r} R₄`. Thus the infimum is attained.
* `optimalFour_explicit` states the result with $R_4=(\sqrt{3}/2)(1+w)$ and the unique $w\in(.13,.14)$ satisfying $w^4+30w^2-72w+9=0$. Existence and uniqueness of the isolated root are established in [Parameters.lean](../TrianglePacking/Parameters.lean). The uniqueness quantifier in this statement concerns $w$. The separate theorem [`uniqueFour`](../TrianglePacking/UniqueFour.lean) proves uniqueness of the arrangement up to isometry and relabeling. The [companion proof](rigidity-four.md) treats its equality cases.

## Local inequalities and cyclic case analysis

[Cycle.lean](../TrianglePacking/Cycle.lean) works over real numbers with exact rational constants. Its namespace is `TrianglePacking.Cycle`.

- `Normal` stores the depth, shorter tangent length and a direction flag. `Long` identifies the turn towards the longer endpoint when the shorter length is below $.165$. The open upper bound $.115$ weakens the depth bound in the draft.
- `Arrow` and `Test` describe the two local regimes. `Pair` requires a choice of arrow for a gap strictly below $120°$ and a choice of principal test between $120°$ and $170°$ inclusive. An arc over $170°$ needs no further data. `localExample` proves that two consecutive arrows and the outer pair can satisfy these local inequalities simultaneously.
- `path`, `noTriple`, `noFork`, `Pair.oneAbove`, `Pair.bothAway`, `Pair.leftAway` and `Pair.rightAway` derive the path, endpoint and large-gap rules. `noFourExterior` exhausts all orders given a total of $360°$, the four successive pairs, and both diagonals read in both directions. The hypothesis on $u$ is $.03466<u$.
- `Sector` supplies the signed span identity, the side-support sum bound, three local pairs, two sets of flank estimates and the conditional tangent estimates. `noThreeAroundInterior` rules out both paths, a fork and a peak. The proof derives the improved bound on $c$, the bound on the excess, the two low depths and the final contradiction for either separator. It uses degrees throughout. Since $1/60 < \pi/180 < 1/50$, the coefficient $1.3$ for outward deviations can be weakened to $78$ in degrees and the support loss $.15$ per radian to $.003$ per degree. The resulting product $.003\cdot78\cdot2.14=.50076$ remains below $1.12$.

[FourLocal.lean](../TrianglePacking/FourLocal.lean) specializes the constants to the isolated root $w_4$ and proves the two circle identities at depths $0$ and $u$. Its proof of `tangent` subtracts the squared radius inequalities and drops two nonnegative squares. `Frame.linear` and `Frame.aboveU` give the lower tangents used for small and large depths. `interiorTangent` gives the central support estimate. `test_of_endpoint` proves all five fields of `Test` from a single endpoint projection and the strict apex inequality.

[FourArrow.lean](../TrianglePacking/FourArrow.lean) proves `principalArrow`, `secondaryArrow`, `secondary_large_impossible` and `wrong_secondary_impossible`. The principal case uses an algebraic chord bound on $[60^\circ,85^\circ]$ in place of concavity. With $c=\cos g$ and $s=\sin g$, the identity $(s-H)(s+H)=(1/2-c)(1/2+c)$ gives $s-H\geq .31(1/2-c)$ on this interval. Since $.31p_*>u$, this gives $u\cos g+p_*\sin g\geq t$.

[FourPairs.lean](../TrianglePacking/FourPairs.lean) combines the alternatives in `Arc.pair`. Then `RingData.excluded` turns the four exterior frames and their projected separation tests into a contradiction for $r^2<R_4^2$. [FourFlank.lean](../TrianglePacking/FourFlank.lean) works from `RawFlank`, which keeps the two possible local support projections and the signs of the relevant supports.

[FourModel.lean](../TrianglePacking/FourModel.lean) also defines a combined projection condition `Relaxed r`. [FourSharp.lean](../TrianglePacking/FourSharp.lean) supplies an exterior ring at the exact radius with successive gaps $60^\circ,180^\circ,60^\circ,60^\circ$, and [Four.lean](../TrianglePacking/Four.lean) gives the corresponding minimum for `Relaxed`. The proof of `lowerFour` directly constructs the branch data under the strict smaller-radius hypothesis. It uses the individual exclusion lemmas for those data.

## From Cartesian triangles to those inequalities

### 1. Sides and normal frames

Assume $0<r<R_4$. The bound `radius_bound` gives $R_4^2<.96161<1$. Evaluating containment at the vertices gives `Inside`. For a triangle with vertices $U,V,W$, the outward normal of $UV$ is $n=((U+V)/2-W)/H$. Its length is one, and $n\cdot U=n\cdot V=n\cdot W+H$. [Frame.lean](../TrianglePacking/Frame.lean) proves `UnitTri.sideFrame` and the rotations to the other two sides, allowing either ordering of the two endpoints. [Charts.lean](../TrianglePacking/Charts.lean) keeps the same set of vertices under cyclic relabeling and proves that the three supports sum to $H$.

In [Classify.lean](../TrianglePacking/Classify.lean), `classify` chooses a side with nonpositive support whenever possible. Otherwise all three supports are positive and the labeling is rotated so that the third support is largest. [Center.lean](../TrianglePacking/Center.lean) proves that a triangle with three positive supports has positive support in every direction. The lemma `centers_disjoint` uses separation to rule out two such triangles.

For an exterior triangle choose a nonpositive side support $-x$ with normal $n$, and take $e=(-n_2,n_1)$. The vertices in this frame are

$$
(-x,z+1/2),\qquad (-x,z-1/2),\qquad (-H-x,z).
$$

Set $p=1/2-|z|$. The apex gives $(H+x)^2+(1/2-p)^2\leq r^2$, hence $x<.115$. This provides the open upper bound required when constructing `Normal`, before any lemma about `Frame` is used. Take `ccw = true` when $z\geq0$. The two directed reaches are $1/2+z$ and $1/2-z$. Since $H^2+1/4=1$ and $r<1$, the apex bound gives $|z|<1/2$ and thus $p>0$. The other two side supports are $x/2+Hp$ and $x/2+H(1-p)$, so the principal side is unique. In [RingBridge.lean](../TrianglePacking/RingBridge.lean), `ofPose` constructs this representation and `Bound r v` directly from the fit of the Cartesian pose. The point $(-x,0)$ belongs to the side, giving $h(d)\geq-x$ for every unit $d$.

### 2. From disjoint interiors to a separating side

The manuscript uses the difference polygon argument of item 2. The Lean proof obtains the same conclusion in two steps.

First, [SeparationInterior.lean](../TrianglePacking/SeparationInterior.lean) identifies the topological interior with strictly positive barycentric coordinates. In [Separation.lean](../TrianglePacking/Separation.lean), `sep_of_disjoint` uses convexity and closure of the interior to show that the first open triangle misses even the second closed one. Geometric Hahn–Banach supplies a weak separating linear functional. Evaluating it at the coordinate vectors represents it by a nonzero vector $n$. The result `Packing.sep` supplies the corresponding inequality on all six vertices.

Second, `Sep.edgeSep` in [Axis.lean](../TrianglePacking/Axis.lean) takes any such line and constructs a separator along a side. Choose a maximizing vertex $X$ of the first triangle and a minimizing vertex $Y$ of the second. For the two remaining vertices $X_i$ and $Y_j$, form the four nonnegative slacks

$$
n\cdot(X-X_i),\qquad n\cdot(Y_j-Y).
$$

A zero slack gives the required edge immediately. Otherwise take a perturbation $q$ perpendicular to $(X-X_1)+(X-X_2)$ and choose its sign so that $q\cdot(Y-X)\geq0$. Its contributions to the first two slacks sum to zero. They cannot both vanish because the first triangle is nondegenerate. Let $D_i$ be the original four slacks and $P_i$ their changes in direction $q$. The number $t=\max_i(-P_i/D_i)$ is positive. The new normal $tn+q$ preserves the separating order between $X$ and $Y$, and all four slacks $tD_i+P_i$ are nonnegative with at least one zero. The sum of the first two remains positive, so the new normal is nonzero. This also covers a zero original gap between the two support vertices.

The lemma `SideFrame.orient_any` identifies the new normal up to positive scale. Then `chart_separate` and `exterior_apart` in [Classify.lean](../TrianglePacking/Classify.lean) turn the separator into one of the six tests of `Pose.Apart` in [ThreeModel.lean](../TrianglePacking/ThreeModel.lean).

### 3. Exterior pairs and cyclic ordering

The lemma `arc_of_apart` in [ArcBridge.lean](../TrianglePacking/ArcBridge.lean) converts each test to a projected alternative. Azimuths in `Pose` describe inward normals in radians. Passing to degrees and reversing both normals preserves the directed gap.

For a counterclockwise gap $g\in[0^\circ,170^\circ]$ from $v$ to $w$, write $s=\mathrm{true}$ for this turn. The reverse ordering uses $s=\mathrm{false}$ and the same unsigned gap. Choose the ordering that matches the side supplying separation.

* If $w$ supplies its principal side, test $v$ in direction $-n_w$. In the frame of $v$ this vector has first component $-\cos g$ and tangent component of magnitude $\sin g$ on the opposite turn. Write $L$ for `reach v (!s)`. The endpoint and apex projections give $x_v\cos g+L\sin g\leq x_w$ and $(H+x_v)\cos g+(L-1/2)\sin g\leq x_w$. These are the fields of `Principal s v w g`.
* If $v$ supplies the side with support $x_v/2+Hp_v$, the opposite of its normal is at $60^\circ$ from $n_v$ toward the long endpoint. When this agrees with $s$, its signed offset from $n_w$ in the chosen orientation is $60^\circ-g$. Let $L'$ be the reach at $w$ along $s$ for a nonnegative offset and along the reverse turn otherwise. The endpoint inequality is $x_v/2+Hp_v+L'\sin|60^\circ-g|\leq x_w\cos|60^\circ-g|$. This is `Secondary s v w g`. When the directions disagree the offset has magnitude $60^\circ+g$ before reduction modulo a full turn. Replacing the actual reach by the minimum $p_w$ gives the third alternative of `Alternative`, including the absolute sine when the offset exceeds $180^\circ$.
* The remaining side of $v$ has support $x_v/2+H(1-p_v)$. The foot bound on $w$ gives the fourth alternative. A tie at $p_v=1/2$ is covered by this case.

Thus reversing $v,w$ and the direction when necessary produces the disjunction in `Arc`. Larger gaps need only nonnegativity. For four exteriors, `Exterior.recenter` chooses representatives in a common interval of length $360^\circ$. The lemma `exclude_ring` in [RingBridge.lean](../TrianglePacking/RingBridge.lean) uses `orderFour` from [Order.lean](../TrianglePacking/Order.lean) to sort the azimuths while preserving all six tests. The lemmas `apart_add_left` and `apart_add_right` justify shifting either angle by a full turn for arcs crossing zero. The four adjacent gaps sum to $360^\circ$. Apply the same pair argument to the two sums for each diagonal, in both cyclic orders. These are precisely the data for `RingData`. Sorting with ties is sufficient since a zero gap will be ruled out by `Arc.pair`.

### 4. The central sector and its two `RawFlank` witnesses

If one triangle contains the origin strictly, label its supports $A,B,C$ with $C$ largest and choose counterclockwise normal angles $0^\circ,120^\circ,240^\circ$ in that order. These labels can be chosen even if two supports coincide. For a direction between two consecutive normals with supports $A,B$, the normal itself is a nonnegative linear combination of those normals with coefficients $\sin(120^\circ-d)/H$ and $\sin d/H$ for offset $d$. The shared vertex realizes both supports, so the same combination gives the directional support. The coefficients are nonnegative and sum to at least one. [CoreSector.lean](../TrianglePacking/CoreSector.lean) derives the sector inequalities in the rotated central chart.

An exterior separating the central triangle must use its principal side, since the central support is positive in every direction. Conversely, a central separating side has positive support at most the exterior depth by the foot bound. It follows in either case that $0<\min(A,B,C)\leq x<.115$, so $C>(H-.115)/2>.375$. A central separating side cannot be the one with support $C$. The lemma `central_cut` in [Center.lean](../TrianglePacking/Center.lean) produces the disjunction in [CentralCut.lean](../TrianglePacking/CentralCut.lean). The lemmas `CentralCut.depth_support`, `leftFlank` and `rightFlank` in [FlankBridge.lean](../TrianglePacking/FlankBridge.lean) derive the sign, range and projection data needed at both extremes.

Lift the three reflected arguments of $-n$ into $[-120^\circ,240^\circ)$ and sort them as $l\leq m\leq r'$. The two adjacent gaps are $\alpha=m-l$ and $\beta=r'-m$. Put $e_1=-l$ and $e_2=r'-120^\circ$. These obey $-240^\circ\leq e_i\leq120^\circ$ and $\alpha+\beta=120^\circ+e_1+e_2$. A common half-turn preserves all gaps, so the three `Arc` witnesses follow from step 3.

At the left extreme take the turn into the span to be counterclockwise and the adjacent support to be $A$. At the right extreme take the turn to be clockwise and the support to be $B$. Write $S$ for the adjacent support. For an outward deviation $d=e_i\geq0$ the other incident support is $D=C$. For a slight inward deviation $-8^\circ<e_i<0$ use $d=-e_i$, reverse the turn, and let $D$ be the other support of the $A,B$ sector. Two cases give `FlankTest`.

* A central separating side must be the adjacent one. The side with support $C$ is already excluded. The wrong one among $A,B$ is at an angle at least $120^\circ$ for an outward deviation, or greater than $112^\circ$ for a slight inward deviation. Its endpoint inequality is impossible since its support is positive and the cosine is negative. For the adjacent side, negating both normals preserves the turn. Its endpoint projection gives $S+L\sin d\leq x\cos d$, with $L$ the reach along the specified turn.
* If the exterior owns the separating side, test the central shared vertex in the reflected direction. The preceding support formula gives $S\sin(120^\circ-d)+D\sin d\leq Hx$.

These cases also cover $e_i=0$. No local projection is required for a larger inward deviation. Finally, in the frame of the side with support $B$, write the opposite vertex as $(B-H,z)$. One has $A=-B/2+H P$ with $P=1/2+z$ or $1/2-z$, depending on the tangent orientation. Its squared radius is $(H-B)^2+(1/2-P)^2\leq r^2$. This supplies `interiorTangent` and the same argument with $A,B$ exchanged supplies its converse orientation. In particular $P=(A+B/2)/H$ gives the first squared inequality in `CentralData`, and interchanging $A,B$ gives the second. The support sum, span identity, three frames, three arcs and two flanks complete the required central data.

In [CentralBridge.lean](../TrianglePacking/CentralBridge.lean), `exclude_center` uses `orderThree` to preserve these tests through sorting, converts the poses by `ofPose`, constructs `CentralData` and applies `CentralData.excluded`. Together with `exclude_ring`, this covers every case of `classify` in `lowerFour`.
