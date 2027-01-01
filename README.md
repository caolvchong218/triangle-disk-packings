# Equilateral triangles in a disk

[中文说明](README.zh-CN.md) · [Interactive diagram](https://caolvchong218.github.io/#triangles) · [Lean statements](TrianglePacking/Explicit.lean) · [Proof guide](docs/formal-scope.md) · [Prior work](docs/literature.md)

## Seven, eight and larger packings

* **Seven.** The [geometric proof](docs/seven.md) gives $R_7=1/(2\sin(\pi/7))$ and uniqueness up to isometry and relabeling. [Illustrated Chinese PDF](papers/seven/seven-zh.pdf). This is a written proof, pending Lean verification and external peer review.
* **Eight.** A [computer-assisted proof draft](papers/eight/README.md) gives $R_8=1.263359169297372\ldots$, the unique root above one of $432R^6-853R^4+536R^2-439=0$, and shows that the 2008 Morandi arrangement is unique up to isometry and relabeling. [Interactive diagram](https://caolvchong218.github.io/?n=8#triangles) · [Chinese PDF](papers/eight/eight-zh.pdf) · [Arithmetic checks](papers/eight/run_checks.py). Pending external review and Lean verification.
* **Larger counts.** [Explore 60 configurations](https://caolvchong218.github.io/triangle-atlas.html#n=366) or [verify the coordinates](constructions/README.md). Fifty-six improve on a fixed Packing Arena snapshot and four extend beyond 1,000. [Translated lattices](constructions/lattice.md) give additional explicit constructions up to 10,000. These are feasible upper bounds.

## Three and four triangles in Lean

How small can a disk be if it must contain three or four equilateral triangles of side one? Each triangle may move and rotate independently. Their interiors must be disjoint. Edges and vertices may touch.

![Attaining configurations with the disk centers marked O and the circle contacts marked by filled dots](docs/two-packings.png)

For both three and four triangles, Lean 4 verifies the **minimum radius** and the **uniqueness of the optimal arrangement** up to a common isometry and relabeling.

| Triangles | Least radius | Written proof | Proof review |
|:--:|:--|:--|:--|
| 3 | $R_3=3(\sqrt{3}-\sqrt{2})=0.953511735587\ldots$ | [English](papers/three/three.pdf) · [中文](papers/three/three-zh.pdf) | [Three triangles](docs/audit-three.md) |
| 4 | $R_4=\frac{\sqrt{3}}{2}(1+w)=0.980597929091\ldots$ | [English](papers/four/four-en.pdf) · [中文](papers/four/four-zh.pdf) | [Four triangles](docs/audit-four.md) |

Here $w$ is the unique real root in $(0.13,0.14)$ of

$$
w^4+30w^2-72w+9=0.
$$

## What the proof must rule out

The pictures show how to attain the radii. A smaller disk could in principle use entirely different contacts. The proof starts with arbitrary real coordinates. For each pair of triangles, disjoint interiors guarantee a separating line along a side of one triangle. This turns the problem into inequalities for side normals and their projections.

At most one triangle can contain the disk center in its interior. When none does, the proof orders normal directions around the circle and uses the fact that the successive gaps add to a full turn. When one does, its sides constrain all remaining directions. In each case a strictly smaller radius leads to a contradiction.

For a statement written entirely with standard Lean and Mathlib objects, see [`threeExplicit` and `fourExplicit`](TrianglePacking/Explicit.lean). The array of vertices is indexed by the triangle and then by the vertex. Each triangle is the convex hull of its three vertices.

The public theorems [`threeAt` and `fourAt`](TrianglePacking/Results.lean) use [`PackingAt`](TrianglePacking/AnyCenter.lean) with an arbitrary center and the usual topological interior. The same file proves `noFourthAtThree`.

## Can an optimal packing look different?

[`uniqueOptimal`](TrianglePacking/Rigidity.lean) compares any two packings at the least feasible radius for three or four triangles. One distance-preserving bijection of the plane takes the first center to the second and sends every filled triangle to its counterpart under a single permutation. With the center fixed, a rotation and possibly a reflection suffice.

| Case | Lean theorem | Equality argument |
|:--|:--|:--|
| Three | [`uniqueThree`](TrianglePacking/UniqueThree.lean) | §4 of the [English paper](papers/three/three.pdf) · [中文](papers/three/three-zh.pdf) |
| Four | [`uniqueFour`](TrianglePacking/UniqueFour.lean) | [Illustrated proof](papers/four/rigidity-en.pdf) · [中文](papers/four/rigidity-zh.pdf) · [Read online](docs/rigidity-four.md) |

The [proof guide](docs/rigidity.md) traces the equality cases from arbitrary packings to the final congruence. In the four-triangle case the proof forces two triangles to share a whole edge through the center.

## Verify

With [elan](https://github.com/leanprover/elan) installed, run these commands from the repository root. Lean and Mathlib are pinned to v4.33.1.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The first command downloads precompiled Mathlib dependencies. The last prints the definitions, theorem statements and axiom dependencies. Compare the [recorded output](checks/audit.txt). The main theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

To build just the radius proofs or the combined rigidity theorem, select the corresponding target.

```sh
lake build TrianglePacking.OptimalThree
lake build TrianglePacking.OptimalFour
lake build TrianglePacking.Rigidity
```

See the [verification guide](docs/formal-scope.md) for a map from the geometric definitions to the final bounds and for optional numerical checks.

## Prior work and provenance

[Erich Friedman](https://erich-friedman.github.io/packing/triincir/) credits both arrangements to 1997. [UVa 10481](https://onlinejudge.org/external/104/p10481.pdf) already uses the four-triangle arrangement. Earlier solution equations imply the same quartic. The [literature review](docs/literature.md) documents the search for proofs that exclude *all* smaller packings. As of 1 January 2027, that search located no earlier matching global lower bound for either case. Priority remains unverified.

OpenAI Codex generated the proofs, formalization and review notes. The manuscripts have not undergone external peer review.
