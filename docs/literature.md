# Prior work on three and four equilateral triangles in a disk

Search date | 1 January 2027
:--|:--
Scope | Congruent equilateral triangles of side 1, independent translations and rotations, disjoint interiors, boundary contact allowed.

**Finding.** Both configurations were known by 1997. The four-triangle radius also appears in earlier code, and the equations there imply the quartic used here. The search found neither an earlier proof of the matching **global lower bound** for either case nor a verified packing with a smaller radius. This is a report on the sources located, with no claim of priority.

## What was already known

Erich Friedman's [Triangles in Circles](https://erich-friedman.github.io/packing/triincir/) credits him with both configurations in 1997. He gives $3(\sqrt3-\sqrt2)$ for three triangles and the truncated value $.980+$ for four. His page describes the smallest *known* circles. [MathWorld](https://mathworld.wolfram.com/TrianglePacking.html) also credits Friedman for these diagrams.

### Three triangles

* A [Puzzling Stack Exchange answer](https://puzzling.stackexchange.com/a/98605) of 27 May 2020 gives $84(\sqrt3-\sqrt2)$ for side 28. Dividing by 28 recovers Friedman's radius. The question specifies the contact arrangement, and the answer assumes an alignment of the center.
* The [Mathelounge discussion](https://www.mathelounge.de/1036652/drei-dreiecke-in-einem-kreis/) of 9–10 October 2023 explicitly asks for a proof of minimality after identifying Friedman's value. The respondent who proposed $1/2+\sqrt3/4$ acknowledged that two vertices would lie outside that circle. Some diagrams are missing from the archive.

### Four triangles

[UVa 10481, *The Gift Wrappers of Hollywood*](https://onlinejudge.org/external/104/p10481.pdf) calls the pictured four-triangle arrangement optimal and asks contestants to compute its radius. The statement gives no argument excluding other arrangements. The gifts have unit height, so for volume $L$ their side is $\sqrt{4L/\sqrt3}$. A [program archived by 3 December 2024](https://github.com/aaafwd/Online-Judge/blob/4c5bc0b715f978d25025b80865803eb825018551/Volume%20104%20%2810400-10499%29/10481.cpp#L29-L37) uses the unit-side coefficient $0.9805979290912716891$.

The comments in [another solution, in a 14 November 2026 snapshot](https://github.com/metaphysis/Code/blob/10db3f09109a6e79653dc444ce7c699296aabc71/UVa%20Online%20Judge/volume104/10481%20The%20Gift%20Wrappers%20of%20Hollywood/program.cpp#L5-L9), give two equations for the diagram. Here is the algebraic link to the quartic. Set the side $a=1$, put $q=2x$ for the solution's horizontal offset $x$, and write $r=\sqrt3(1+w)/2$. Those equations become

$$
r^2=1-q+q^2=\left(1-\frac w2+q\right)^2+\frac{3w^2}{4}.
$$

Subtracting gives $(3-w)q=w(1-w)$. Substitution then gives

$$
4(3-w)^2(1-q+q^2-r^2)=w^4+30w^2-72w+9=0.
$$

The root in $(0.13,0.14)$ gives the quoted radius. This computation determines the radius for that particular arrangement. A proof of optimality must also cover arrangements with different contacts and orientations.

## Records and formal proofs

The [Packing Arena table](https://packingarena.pages.dev/triincir/) distinguishes [feasibility certificates from optimality proofs](https://packingarena.pages.dev/about/). In its 1 January 2027 snapshot both cases have empty fields for a best proof and a first Lean proof. The following are the bounds recorded there, without an independent audit of the cited proofs.

| Case and archived record | Radius of the coordinate certificate | Lower bound listed | Source of the lower bound |
|---|---:|---:|---|
| [3](https://github.com/Darkstorme697/PackingArena-Verify/blob/c8c50ee111c41ed7aec77dc3dcae2dd900dcb774/data/records/triincir/3.json) | 0.953511735588 | 0.73919891974 | [Three triangles in a square](https://github.com/ChungusLord123/three-triangles-in-a-square/tree/1f93f3c04b01a32cfbefbfe1244b0237409d3b03), described there as a proof candidate. A disk of radius $r$ fits in a square of side $2r$. |
| [4](https://github.com/Darkstorme697/PackingArena-Verify/blob/c8c50ee111c41ed7aec77dc3dcae2dd900dcb774/data/records/triincir/4.json) | 0.980597929092 | 0.7465337851 | [Four regular hexagons in a disk](https://github.com/Kiaelen/packing-in-disks/blob/5ad59be1645968201332415c173672e85a3ecb1e/arena/hexincir-4.lean). Trisecting the sides and cutting off the corners of each triangle leaves a regular hexagon of side $1/3$. |

[MinMax Arena P84](https://minmaxarena.com/en/problems/triangles-in-disc) also had no proof on file. Both the [November 2026 edition](https://minmaxarena.com/data/editions/2026-11/triangles-in-disc.json) and the [live dataset](https://minmaxarena.com/data/triangles-in-disc.json) generated at 2027-01-01T13:57:14.186Z label both entries as AI submissions and mark both as unsettled. These catalogs share Friedman's source. Their status fields describe the contents of the catalogs.

## Search coverage and limits

Searches covered Crossref titles, arXiv full text, indexed web pages and forum discussions, GitHub repositories, code and commits, and the two record catalogs. Queries included “equilateral triangles in a disk”, “smallest circle”, “circular container”, “packing regular polygons”, the equivalent largest common side in a unit disk ($1/r$), both radius prefixes, the quartic, “triincir”, “P84”, “10481” and “Lean”. Searches also used Chinese, French, German, Japanese, Russian and Spanish formulations, including “等边三角形装入圆盘” and “gleichseitige Dreiecke Kreisscheibe überlappungsfrei”.

Related work includes [packing disks inside a triangle](https://arxiv.org/abs/math/0406252), [parallel packing in a square](https://arxiv.org/abs/2605.09406) and [optimizing polygon placements on a grid](https://doi.org/10.1134/S0965542516080066). Each changes the objects, container or allowed motions. Search indexes can miss work under other terminology, unpublished proofs and older forum posts. The earlier Matheraum thread linked from Mathelounge was inaccessible.
