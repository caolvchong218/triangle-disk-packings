# Equality at the minimum radius

[`uniqueOptimal`](../TrianglePacking/Rigidity.lean) compares two arbitrary optimal packings of the same size, for $n=3$ or $4$. The hypothesis `IsLeast` refers to all feasible packings, with the [same geometric conditions](formal-scope.md) as the radius problem. The [minimum-radius theorems](../TrianglePacking/Results.lean) supply existence.

The conclusion gives a bijection $g$ of the entire plane and a permutation $\sigma$ of the triangles. It takes the first disk center to the second, preserves squared Euclidean distances for all pairs of points, and satisfies

$$
x\in T_i \quad\Longleftrightarrow\quad g(x)\in U_{\sigma(i)}
$$

for every index and every point, using the closed convex hull of each vertex triple. Thus the arrangement has one congruence class. Reflections are allowed. The theorem asserts existence of a matching isometry and permutation, with no claim that these maps themselves are unique.

## Three triangles

The [paper, §4](../papers/three/three.pdf) and [review](audit-three.md) give the geometric argument.

1. [ClosedThree](../TrianglePacking/ClosedThree.lean) and [RigiditySpan](../TrianglePacking/RigiditySpan.lean) handle the limiting inequalities, including the case of a triangle containing the center in its interior.
2. If all three pairs were ordinary, each gap would be at least $120^\circ$. Three such gaps force equality everywhere. The depths would have to alternate between zero and a positive value around an odd cycle. [RigidityAngles](../TrianglePacking/RigidityAngles.lean) and [RigidityBridge](../TrianglePacking/RigidityBridge.lean) force an exceptional pair at $60^\circ$.
3. [RigidityThird](../TrianglePacking/RigidityThird.lean) fixes the last triangle. [`normalThree`](../TrianglePacking/UniqueThree.lean) gives exactly the three frames in [`NormalThree`](../TrianglePacking/RigidMotion.lean). Up to rotation and reflection their principal normal angles are $0^\circ,60^\circ,240^\circ$.

## Four triangles

Read the [illustrated proof](../papers/four/rigidity-en.pdf) or the [online version](rigidity-four.md). The equality analysis retains the endpoint $120^\circ$ in the short-gap test.

1. [CriticalCenter](../TrianglePacking/CriticalCenter.lean) excludes the case of a triangle strictly containing the center. Boundary contacts remain admissible.
2. [CriticalArrow](../TrianglePacking/CriticalArrow.lean) and [CriticalPairs](../TrianglePacking/CriticalPairs.lean) give directed constraints for short gaps. [CriticalCycle](../TrianglePacking/CriticalCycle.lean) and [CriticalPath](../TrianglePacking/CriticalPath.lean) force a directed path with successive depths $0,u,t$ and two gaps of $60^\circ$.
3. The two tests in [CriticalLast](../TrianglePacking/CriticalLast.lean) force the fourth depth and angular deviation to vanish. [CriticalPlacement](../TrianglePacking/CriticalPlacement.lean) and [CriticalRing](../TrianglePacking/CriticalRing.lean) recover the Cartesian labels. [`normalFour`](../TrianglePacking/UniqueFour.lean) gives [`NormalFour`](../TrianglePacking/RigidFourMotion.lean), with successive gaps $60^\circ,60^\circ,60^\circ,180^\circ$. The two depth-zero triangles share a complete edge through the center.

## One motion for the whole packing

The frames specify each triangle by an angle, a signed distance and a midpoint offset. In both normal forms the only continuous parameter left is one common angle. One sign records a common choice of orientation. [RigidCoordinates](../TrianglePacking/RigidCoordinates.lean) relates frames to plane maps and [RigidTranslate](../TrianglePacking/RigidTranslate.lean) restores the disk centers. This yields [`uniqueThree`](../TrianglePacking/UniqueThree.lean) and [`uniqueFour`](../TrianglePacking/UniqueFour.lean) at the exact radii. The combined theorem identifies any least radius with the corresponding exact value and rewrites the triangles using [convex hulls](../TrianglePacking/Hull.lean).

The [audit transcript](../checks/audit.txt) includes the statements and their axiom dependencies. The manuscripts explain the geometry. Lean checks the formal terms, independently of the text and figures.
