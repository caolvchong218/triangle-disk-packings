# Repeating an upper-bound experiment

The [published coordinates](../certificates) and [offline verifier](../verify.py) suffice to check feasibility. This optional experiment searches for candidate coordinates again. It is independent of the seven-triangle proof.

## Two examples

Use a C++17 compiler and Python 3.10 or later. In a working directory containing this folder and its parent, save the archived [100-piece record](https://raw.githubusercontent.com/Darkstorme697/PackingArena-Verify/0543a2a6c79e78a96f5ec66b5d7b75659a24642d/data/records/triincir/100.json) as `100.json` and the [368-piece record](https://raw.githubusercontent.com/Darkstorme697/PackingArena-Verify/0543a2a6c79e78a96f5ec66b5d7b75659a24642d/data/records/triincir/368.json) as `368.json`. Both are August Zonkjer's Packing Arena deposits, licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). From this folder run

```sh
g++ -std=c++17 -O3 -march=native search.cpp -o search.exe
python -IB experiment.py ./search.exe 100.json 100 new100.json
python -IB experiment.py ./search.exe 368.json 366 new366.json --attempts 6
```

The script checks the supplied source, runs the solver in a temporary directory, and checks the new geometry before writing a new file. It expects a full decimal placement list with unit sides. For records that refer to the first pieces of another file, supply the full source file in the last column of the [comparison table](../README.md).

The reference runs with GCC 13.2 and Python 3.12 on Windows produced the coordinates in [100.json](../certificates/100.json) and [366.json](../certificates/366.json). Local optimization is sensitive to the floating-point implementation. Other builds may reach different local minima. The exact checks of the exported coordinates are portable.

## Objective

Each pose consists of a center and an angle of an outward side normal. Let $v_{ik}$ be the unit normals of piece $i$, with consecutive angles separated by $120^\circ$. Vertices are $C_i-v_{ik}/\sqrt3$. Test both orders of every pair. For a potential separating side of $i$ with normal $v$, its signed overlap with $j$ along that axis is

$$
 v\cdot(C_i-C_j) + \frac{1}{2\sqrt3}
 + \frac{\max_k v\cdot v_{jk}}{\sqrt3}.
$$

The maximum term is the same for all six choices, by threefold symmetry. The minimum overlap over the six axes is nonpositive precisely when a separating side exists. The objective adds half the squared positive part of each minimum and of each vertex's excess distance beyond the disk to a small multiple of the radius. The code smooths the maximum near tied vertices during optimization and decreases the smoothing scale and radius weight in stages. It uses limited-memory BFGS and a backtracking line search.

The neighbor list stores pairs within $\sqrt{1.8}$ at the last refresh. Each center may move at most $0.09$ between refreshes, leaving the search cutoff above the circumdisk separation distance $2/\sqrt3$. The verifier checks every pair independently.

## Search modes

* With equal counts, the program perturbs groups of nearby pieces before reoptimization. The runs used 22 trials with seed 1, 17 with seed 2, 10 with seed 3 or 52 with seed 8.
* For smaller targets it removes pieces preferentially near the outside, then jointly relaxes the survivors. These runs used six trials. The 768-piece file was subsequently obtained by truncating the 769-piece result.
* For targets above 1,000 the program uses a 1,000-piece source, inserts the additional pieces in an outer ring and runs four attempts with different initial phases.

[experiment.py](experiment.py) enlarges the scale of the centers slightly to compensate for residual penetration, rounds up the radius and writes decimal half-angle tangents. Its exact acceptance test uses [verify.py](../verify.py).
