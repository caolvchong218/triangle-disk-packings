# Optimal packing of eight equilateral triangles in a disk

**[English paper](eight.pdf)** · [English LaTeX](eight.tex) · **[中文论文](eight-zh.pdf)** · [中文 LaTeX](eight-zh.tex) · [Interactive diagram](https://caolvchong218.github.io/?n=8#triangles)

For eight unit equilateral triangles with disjoint interiors, the proposed minimum radius is the unique root greater than one of

$$
432R^6-853R^4+536R^2-439=0,\qquad R=1.2633591692973720946\ldots .
$$

The article gives a computer-assisted proof of the lower bound and uniqueness up to a common isometry and relabeling. [Erich Friedman’s catalog](https://erich-friedman.github.io/packing/triincir/) credits the arrangement to Maurizio Morandi in April 2008. The paper starts with an arbitrary packing and derives the contacts at equality.

OpenAI Codex generated the argument, manuscript and programs. This public working draft awaits human review and independent peer review. There is no Lean verification or claim of priority. The [earlier public notes and code](https://github.com/caolvchong218/triangle-disk-packings/tree/3811e34a0deeb3fb571c5451f5a6fc7db9c31024/papers/eight) remain available.

## Reproducing the checks

Run the following from the repository root with Python 3.10 or later. No third-party modules are needed.

~~~console
python -ISB papers/eight/run_checks.py
~~~

Compare with the [reference output](../checks.txt). The programs verify the exact coordinates, scalar bounds and interval exclusions. The geometric reduction and analysis of equality are in the paper. The two editions use different section and equation numbers.

To typeset the papers, run pdfLaTeX twice on the English source and XeLaTeX twice on the Chinese source from this directory. The Chinese source uses the Windows fonts in the ctex Windows font set. Each source contains its own TikZ drawing.

## 中文说明

本文研究八个边长为 1 的等边三角形在圆盘中的装填。每块可以独立平移和旋转，允许边界接触。文稿从任意可行摆法出发，推导出一个包含圆心的三角形和外围三组。外围七块必须按 $3+2+2$ 分组，最终的不等式取等时，所有三角形的位置和朝向都随之确定。

构型由 Maurizio Morandi 于 2008 年找到。本文给出全局最优性和唯一性的计算机辅助证明，允许整体等距变换与重新编号。证明、程序和论文由 OpenAI Codex 生成，仍待人工审阅及外部同行评审，未经 Lean 形式化验证，不主张首证。另可阅读[早期八页图解](../eight-zh.pdf)和[分步证明](../README.md)。
