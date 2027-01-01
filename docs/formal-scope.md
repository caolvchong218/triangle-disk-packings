# Reading the formal proof

The fully expanded statements [`threeExplicit` and `fourExplicit`](../TrianglePacking/Explicit.lean) use only real pairs, squared distance, convex hulls and topological interiors. Each row of the vertex array has three entries. [Hull.lean](../TrianglePacking/Hull.lean) identifies the closed barycentric triangle with the convex hull of those entries. The equivalence of feasible radii is proved in both directions for an arbitrary number of triangles.

For a shorter formulation, start with [Results.lean](../TrianglePacking/Results.lean). The theorem `threeAt` has one argument, the disk center. Its conclusion has the following form.

```lean
IsLeast {r : ℝ | ∃ T : Fin 3 → Tri, PackingAt T c r}
  (3 * (Real.sqrt 3 - Real.sqrt 2))
```

`IsLeast S R` includes both `R ∈ S` and the assertion that every element of `S` is at least `R`. The four-triangle theorem `fourAt` uses `Fin 4` and specifies the root and its interval in the statement. [Parameters.lean](../TrianglePacking/Parameters.lean) proves existence and uniqueness of the root in that interval independently of packing. The theorem `radius_gap` gives $R_3<R_4$, and `noFourthAtThree` excludes four triangles at the three-triangle optimum.

## What counts as a packing?

* [Geometry.lean](../TrianglePacking/Geometry.lean) defines a point as a pair of reals. A triangle is three such points. `UnitTri` sets all three squared Euclidean distances to one. The formula for `d2` is explicit, so the choice of the default metric on a product does not affect the disk.
* [Solid.lean](../TrianglePacking/Solid.lean) defines `ClosedTri` as all convex combinations of the three vertices. The condition applies to the entire filled triangle. The lemma `packing_of_certificates` allows constructions to be verified using vertex containment and weak separating lines.
* [AnyCenter.lean](../TrianglePacking/AnyCenter.lean) defines `PackingAt` with a nonnegative radius and pairwise disjoint topological interiors. Every nonempty packing has positive radius. Translation to and from the origin gives `exists_packingAt_iff`. [SeparationInterior.lean](../TrianglePacking/SeparationInterior.lean) proves that positive barycentric coordinates describe exactly the topological interior for a unit triangle.

All triangles have their own coordinates. There is no prescribed symmetry, ordering, orientation, tangency or choice of separating edges in these definitions.

## From arbitrary coordinates to the lower bounds

1. [Separation.lean](../TrianglePacking/Separation.lean) obtains weak separation from disjoint interiors, using convex separation in Mathlib. [Axis.lean](../TrianglePacking/Axis.lean) shows that a separating line can be chosen along an edge of one triangle, including in the presence of boundary contact.
2. [Frame.lean](../TrianglePacking/Frame.lean) and [Charts.lean](../TrianglePacking/Charts.lean) construct orthonormal coordinates for the sides, allowing both endpoint orders. [Classify.lean](../TrianglePacking/Classify.lean) selects a side of nonpositive support if one exists. Otherwise all supports are positive. [Center.lean](../TrianglePacking/Center.lean) proves that two separated triangles cannot both be in this second case.
3. For **three triangles**, [`threeLayout`](../TrianglePacking/OptimalThree.lean) produces the alternatives of [ThreeModel.lean](../TrianglePacking/ThreeModel.lean) from the Cartesian packing. The exterior case uses [angular separation](../TrianglePacking/ThreeOuter.lean). The other case uses the [central sector](../TrianglePacking/ThreeInterior.lean) and [span bound](../TrianglePacking/ThreeSpan.lean). This yields `lowerThree`. See the [written review](audit-three.md) for the corresponding geometric argument.
4. For **four triangles**, [`lowerFour`](../TrianglePacking/OptimalFour.lean) assumes a strictly smaller disk. In the exterior case [ArcBridge.lean](../TrianglePacking/ArcBridge.lean) and [RingBridge.lean](../TrianglePacking/RingBridge.lean) derive ordered pair data, including both diagonals. In the central case [FlankBridge.lean](../TrianglePacking/FlankBridge.lean) and [CentralBridge.lean](../TrianglePacking/CentralBridge.lean) derive the sector and endpoint data. [Cycle.lean](../TrianglePacking/Cycle.lean) proves the contradictions from the local inequalities. The [four-triangle review](audit-four.md) and [endpoint notes](flank.md) explain the signs and angle conventions.

The intermediate theorems about projected data have geometric hypotheses. The proofs above establish those hypotheses from the Cartesian packing. In particular, the theorem about the relaxed model in [Four.lean](../TrianglePacking/Four.lean) alone would be insufficient to conclude the result.

## Attainment and scope

[UpperThree.lean](../TrianglePacking/UpperThree.lean) and [UpperFour.lean](../TrianglePacking/UpperFour.lean) give exact packings using the coordinates in [WitnessThree.lean](../TrianglePacking/WitnessThree.lean) and [WitnessFour.lean](../TrianglePacking/WitnessFour.lean). These use the same origin-centered predicate as the lower bounds. The final step translates the two statements to an arbitrary disk center.

For three and four triangles the [rigidity proofs](rigidity.md) analyze all cases at the minimum radius. [`uniqueOptimal`](../TrianglePacking/Rigidity.lean) states the resulting congruence of two optimal packings directly in terms of their convex hulls. The proof scripts and the papers occasionally take different routes, particularly for the separation and trigonometric inequalities.

## Reproducing the checks

Run the commands from the repository root with the pinned [Lean version](../lean-toolchain) and [dependency revisions](../lake-manifest.json).

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

[Audit.lean](../Audit.lean) prints the definitions, statements and axiom dependencies. See the [transcript](../checks/audit.txt). The only dependencies reported by `#print axioms` for the main results are propositional extensionality, classical choice and soundness of quotients.

An optional [Python script](../checks/constants.py) checks selected rational inequalities and bounds in the manuscripts using only the standard library.

```sh
python -I -B checks/constants.py
```

Lean uses exact reals and proves its inequalities internally. It does not read the numerical script, its output, the diagrams or the manuscripts.

To rebuild the PDFs, work in [papers/three](../papers/three) and run XeLaTeX twice on each of `three.tex` and `three-zh.tex`. In [papers/four](../papers/four), run pdfLaTeX twice on `four-en.tex` and XeLaTeX twice on each of `four-zh.tex`, `rigidity-en.tex` and `rigidity-zh.tex`. Keep `rigidity-figures.tex` in the same directory. The Chinese sources specify the CTeX Windows font set.
