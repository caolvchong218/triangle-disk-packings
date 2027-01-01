# Projection estimates at the ends of the sector

Theorem `TrianglePacking.FourLocal.RawFlank.flank` in [FourFlank.lean](../TrianglePacking/FourFlank.lean) takes a `RawFlank turn v e A C` and a [`Frame v`](../TrianglePacking/FourLocal.lean) and proves all seven fields of [`Cycle.Flank turn v e A C`](../TrianglePacking/Cycle.lean). These are the endpoint estimates in §5 of the four-triangle manuscript. The input still requires the geometric choice of a sector, the frame of an exterior triangle and the appropriate separating-side alternatives.

## Sign convention

The sector spans $120^\circ$ between the normals of the central triangle's two sides with smaller supports. At the left end the turn into the sector is counterclockwise, coded by `true`. At the right end it is clockwise, coded by `false`. The signed deviation $e$ of the reflected normal $-n$ is positive outside the sector. All Lean angle parameters here are in degrees, with `rad` used in trigonometric functions.

Write $A$ for the adjacent central side support and $C>0.375$ for the largest. For $e\ge0$, the turn from $-n$ toward the adjacent normal points into the sector. Negating both vectors preserves the turn. Consequently a test by that side uses the endpoint at tangent distance `reach v turn`, which exceeds $0.835$ under `Long v turn`. For $-8<e<0$, the test uses the opposite turn and the other adjacent central support is some $B>0$. The proof requires no projection test for $e\le-8$.

For unsigned deviation $d$ and adjacent support $D$, the alternatives in `FlankTest` are

$$
A+\operatorname{reach}\sin d\le x\cos d
\quad\text{or}\quad
A\sin(120^\circ-d)+D\sin d\le xH.
$$

The first tests an exterior endpoint against the central side. At $d=0$ the endpoint choice is immaterial. The second tests the central vertex against the exterior principal side. The outward case uses $D=C$. The inward case uses $D=B$.

To see why only the adjacent central side can supply a separating side here, a central support used for separation must be at most $x<0.115$. This excludes the largest support. The other small side normal is at least $120^\circ$ away from the reflected normal when $0\le e\le120$, and more than $112^\circ$ away when $-8<e<0$. At such angles a positive central support cannot satisfy the endpoint test since the cosine is negative. The [central cut](../TrianglePacking/Center.lean) and [flank lemmas](../TrianglePacking/FlankBridge.lean) derive these alternatives. [CentralBridge.lean](../TrianglePacking/CentralBridge.lean) assembles them for the two ends of the sector.

## Bounds checked in Lean

* The apex inequality gives $p>2.94x$ by Cauchy–Schwarz. On $[19^\circ,120^\circ]$, $\sin d>0.325$ and $\cos d\le0.95$. Since $2.94\cdot0.325>0.95$, the first test fails there. The second fails because $0.375\cdot0.325>0.115H$.
* With the long endpoint facing inward, either outward test gives $x\ge0.43\sin d$. The sine lower bounds $0.05$ at $3^\circ$ and $0.135$ at $8^\circ$ yield the two small-depth conclusions. To cover angles past $90^\circ$, the proof evaluates the sine at the supplementary angle.
* For $|e|<8^\circ$ the central coefficient $\sin(120^\circ-|e|)$ is at least $H$, giving $A\le x$ for either sign. If $C>0.75$ and the tested endpoint is long, an outward test gives $x-A\ge0.8\sin d$. The cubic sine bound gives $d\le62\sin d$ in degrees. Since $62<78\cdot0.8$, this implies $e\le78(x-A)$. For inward deviations the sign and $A\le x$ already suffice.
