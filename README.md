# Equilateral triangles in a disk

[中文说明](README.zh-CN.md) · [Interactive diagram](https://caolvchong218.github.io/#triangles) · [Lean statements](TrianglePacking/Explicit.lean) · [Proof guide](docs/formal-scope.md) · [Prior work](docs/literature.md)

How small can a disk be if it must contain three or four equilateral triangles of side one? Each triangle may move and rotate independently. Their interiors must be disjoint. Edges and vertices may touch.

![Attaining configurations with the disk centers marked O and the circle contacts marked by filled dots](docs/two-packings.png)

The Lean 4 proofs establish both **attainment** and a **global lower bound** for each minimum.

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

The public theorems [`threeAt` and `fourAt`](TrianglePacking/Results.lean) use [`PackingAt`](TrianglePacking/AnyCenter.lean) with an arbitrary center and the usual topological interior. The same file proves `noFourthAtThree`. The three-triangle manuscript also gives a **written** classification of the equality case. That classification is outside the Lean results. The uniqueness statement for four triangles concerns the algebraic parameter $w$.

## Verify

With [elan](https://github.com/leanprover/elan) installed, run these commands from the repository root. Lean and Mathlib are pinned to v4.33.1.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The first command downloads precompiled Mathlib dependencies. The last prints the definitions, theorem statements and axiom dependencies. Compare the [recorded output](checks/audit.txt). The main theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

Each origin-centered proof can also be built on its own.

```sh
lake build TrianglePacking.OptimalThree
lake build TrianglePacking.OptimalFour
```

See the [verification guide](docs/formal-scope.md) for a map from the geometric definitions to the final bounds and for optional numerical checks.

## Prior work and provenance

[Erich Friedman](https://erich-friedman.github.io/packing/triincir/) credits both arrangements to 1997. [UVa 10481](https://onlinejudge.org/external/104/p10481.pdf) already uses the four-triangle arrangement. Earlier solution equations imply the same quartic. The [literature review](docs/literature.md) documents the search for proofs that exclude *all* smaller packings. As of 1 January 2027, that search located no earlier matching global lower bound for either case. Priority remains unverified.

OpenAI Codex generated the proofs, formalization and review notes. The manuscripts have not undergone external peer review.
