# 圆盘内的单位等边三角形装填

[English](README.md) · [互动演示](https://caolvchong218.github.io/#triangles) · [Lean 主定理](TrianglePacking/Explicit.lean) · [证明路线](docs/formal-scope.md) · [文献检索记录](docs/literature.md)

## 工作论文

**[圆盘内六个和七个等边三角形装填的线性稳定性](papers/regular/regular-zh.pdf)** · [英文原稿](papers/regular/regular.pdf) · [LaTeX](papers/regular/regular.tex) · [公开版本记录与时间戳](records/regular-v1/README.md)

半径仅比最小值大 $\varepsilon$ 时，将整盘对齐并重新编号后，每个顶点偏离正多边形构型中相应位置的距离均为 $O(\varepsilon)$，且线性阶不能改进。本文由 OpenAI Codex 生成，尚待人工审阅和外部同行评审，未用 Lean 验证。时间戳覆盖英文稿及此前的仓库快照，中文译稿随后加入。

**[圆盘内八个等边三角形的最优装填与唯一性](papers/eight/article/eight-zh.pdf)** · [英文稿](papers/eight/article/eight.pdf) · [源码与复现说明](papers/eight/article/README.md) · [公开版本记录与时间戳](records/eight-v1/README.md)

从任意摆法出发，文稿证明圆心必在一块内部，其余七块只能按 $3+2+2$ 分组。相向两翼的角度约束和中心块的三条边高之和共同迫使等号成立，唯一确定了 Morandi 在 2008 年找到的构型。证明、程序和论文由 OpenAI Codex 生成，尚待人工审阅和外部同行评审，未用 Lean 验证。

## 七块、八块与更大规模的构型

- **七块。** 最小半径为 $R_7=1/(2\sin(\pi/7))$。取等时只能沿圆内接正七边形的七条边向内作等边三角形，允许整体旋转、镜像和重新编号。[中文图解证明](papers/seven/seven-zh.pdf) · [英文证明](docs/seven.md)。这是书面证明，尚未经 Lean 验证或外部同行评审。
- **八块。** 最小半径 $R_8=1.263359169297372\ldots$ 是 $432R^6-853R^4+536R^2-439=0$ 唯一大于 1 的根。计算机辅助证明稿给出了全局最优性和唯一性，取等时只能得到 Morandi 在 2008 年找到的摆法，允许整体旋转、镜像和重新编号。[互动图](https://caolvchong218.github.io/?n=8#triangles) · [八页中文图解](papers/eight/eight-zh.pdf) · [完整英文证明与核验程序](papers/eight/README.md)。尚未经 Lean 验证或外部同行评审。
- **大规模装填。** [打开 60 组交互图集](https://caolvchong218.github.io/triangle-atlas.html#n=366) · [核对坐标和原始记录](constructions/README.md)。相对于固定版本的 Packing Arena 存档，有 56 个块数的半径得到改进，另外四组超过 1000 块。[三角网格构造](constructions/lattice.md)还覆盖 2027 块和 10000 块。这些结果只证明相应半径可行。

## 三块和四块的 Lean 证明

在一个闭圆盘里放入三个或四个边长为 1 的实心等边三角形。每个三角形可以独立平移、旋转，彼此内部不能重叠，顶点和边可以接触。圆盘的最小半径是多少？

三块、四块的**最小半径**和**最优摆法的唯一性**都已用 Lean 4 证明。整体旋转、镜像和重新编号视为同一种摆法。

![左右两图分别给出三块和四块的最优摆法，空心点为圆心，实心点为圆周上的接触点](docs/two-packings.png)

| 个数 | 最小半径 | 书面证明 | 逐步复核 |
|:--:|:--|:--|:--|
| 3 | $R_3=3(\sqrt{3}-\sqrt{2})=0.953511735587\ldots$ | [中文](papers/three/three-zh.pdf) · [English](papers/three/three.pdf) | [三块](docs/audit-three.md) |
| 4 | $R_4=\frac{\sqrt{3}}{2}(1+w)=0.980597929091\ldots$ | [中文](papers/four/four-zh.pdf) · [English](papers/four/four-en.pdf) | [四块](docs/audit-four.md) |

这里 $w$ 是下列方程在 $(0.13,0.14)$ 中的唯一实根。

$$
w^4+30w^2-72w+9=0.
$$

## 为什么不能再小一点？

图中的坐标只能说明这个半径足够大。要证明它最小，还得排除所有其他摆法，包括接触关系完全不同的那些。

关键的一步是证明，任意两个内部不交的三角形，总能沿其中一条边所在的直线将二者分开。这样，每一对三角形都给出一组关于边的法向和顶点投影的约束。接着看圆心落在哪里。

- 如果圆心不在任何三角形内部，就把选出的法向绕圆心排序。相邻方向的夹角加起来恰为一整圈。在更小的圆盘里，各对三角形所要求的角度无法同时满足。
- 如果圆心在某个三角形内部，另外每个三角形都必须避开它。中心三角形的三条边会限制其余三角形能占据的方向。把这些限制与它们互相分离所需的角度合起来，同样产生矛盾。

想直接核对题意，可以先看 [`threeExplicit` 和 `fourExplicit`](TrianglePacking/Explicit.lean)。这里每一行存一个三角形的三个顶点，用 Mathlib 的凸包和拓扑内部直接写出装填条件。

[`threeAt` 和 `fourAt`](TrianglePacking/Results.lean) 同时证明了**有摆法达到所给半径**和**任意摆法都不能用更小的圆盘**。[`PackingAt`](TrianglePacking/AnyCenter.lean) 允许任意圆心，用通常的拓扑内部表述互不重叠。`noFourthAtThree` 还证明了半径为 $R_3$ 时放不下第四块。

## 能不能换一种摆法，刚好也达到最小半径？

[`uniqueOptimal`](TrianglePacking/Rigidity.lean) 证明，任取两组最优装填，先把两个圆心对齐，再对整盘做一次旋转，必要时再做一次镜面反射，重新编号后，每一块实心三角形都完全重合。所有三角形共用同一个变换。

| 个数 | Lean 定理 | 取等证明 |
|:--|:--|:--|
| 三块 | [`uniqueThree`](TrianglePacking/UniqueThree.lean) | [中文原稿](papers/three/three-zh.pdf)第 4 节 · [English](papers/three/three.pdf) |
| 四块 | [`uniqueFour`](TrianglePacking/UniqueFour.lean) | [中文图解证明](papers/four/rigidity-zh.pdf) · [在线阅读](docs/rigidity-four-zh.md) · [English](papers/four/rigidity-en.pdf) |

以四块为例，图中两块三角形共用一条经过圆心的完整边。证明从任意摆法出发，推导出这个接触关系在最优时必然出现。[形式化路线](docs/rigidity.md)列出了确定各块位置和方向的关键引理。

## 如何复核

安装 [elan](https://github.com/leanprover/elan) 后，在仓库根目录运行以下命令。项目已固定 Lean 和 Mathlib 的版本。

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

最后一条命令会打印定义、定理和公理依赖，可与[本次检查输出](checks/audit.txt)对照。主定理只依赖 `propext`、`Classical.choice`、`Quot.sound`。单独编译三块或四块时，可以分别运行 `lake build TrianglePacking.OptimalThree` 或 `lake build TrianglePacking.OptimalFour`。编译两个唯一性证明可运行 `lake build TrianglePacking.Rigidity`。

## 此前已有的结果

[Erich Friedman 的装填表](https://erich-friedman.github.io/packing/triincir/)把两种构型都追溯到 1997 年。[UVa 10481](https://onlinejudge.org/external/104/p10481.pdf) 也早已使用四块的摆法，从已有题解的方程可以推出同一个四次方程。截至 2027 年 1 月 1 日，[本次检索](docs/literature.md)没有找到能排除所有更小圆盘的既有证明，无法据此认定首证。

证明、Lean 形式化和复核记录由 OpenAI Codex 生成。书面稿尚未经外部同行评审。
