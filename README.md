# 欧拉图的强多数边染色

[阅读三页中文证明](Eulerian-Strong-Majority.pdf) · [XeLaTeX 源码](Eulerian-Strong-Majority.tex) · [七种构型](patterns.tex) · [复核脚本](verify.py)

**Strong majority edge-colorings of Eulerian graphs.** This manuscript gives a constructive proof of the three-color bound in [Conjecture 5 of Antoniuk, Prorok and Salia](https://arxiv.org/abs/2607.00212). The proof is self-contained. The optional Python script independently checks the finite cases. This draft has not been peer-reviewed.

对每个顶点度数均为偶数的有限简单图 $G$，可以用至多三种颜色染边，使每条边的邻边中任一颜色至多占一半。具体地，对任意边 $e=uv$ 和任意颜色 $\alpha$，染色 $\varphi$ 满足

$$
\bigl|\{f\in N_G(e) \mid \varphi(f)=\alpha\}\bigr|
\leq \frac{d_G(u)+d_G(v)-2}{2}.
$$

这里 $N_G(e)$ 只包含与 $e$ 有公共端点的其他边。三角形的三条边必须异色，因此常数 $3$ 最优。

## 证明思路

1. **沿欧拉回路配对。** 若能选出 $|E(G)|\bmod 3$ 个两两不相邻的二度点，就在经过这些点时保留颜色，在其他位置循环换色。这样每条边的邻边都能分成异色对。
2. **保留连通性。** 在剩余情形中，选择一个长度至少为四的环，使删去环边后含根的连通分量尽可能大。替换环的论证表明，余图仍连通，因而存在经过所有环上顶点的欧拉回路。
3. **选择切分。** 在环上取四个连续顶点，在另一条回路上各固定一次访问。通过模三分类和抽屉原理，证明至少有一种两点或三点切分落入七行表中。两点切分统一排序四段，故两条回路分别给出 **01 和 22** 或 **22 和 01** 时都使用第 3 行。
4. **逐段染色并合并。** 在切分处保留四度接合点，其余访问暂作二度副本。逐段选取三色周期，并验证每条边的邻边计数。每个副本的关联边中每色也至多占一半，所以合并回原图后条件仍成立。

## 独立复核

在仓库根目录运行以下命令。脚本只依赖 Python 3 的标准库，论文和脚本共同读取 [patterns.tex](patterns.tex)。

~~~bash
python3 verify.py
~~~

| 检查内容 | 范围 |
| --- | --- |
| 切分存在性 | 972 种抽象状态，逐一尝试六对候选点和一个固定三点组 |
| 染色表 | 7 行、34 段，核对每个接合点的颜色分布及首末颜色限制 |
| 邻边直接计数 | 672 个拆分图，段长取 1 至 7，排除会产生平行边的组合 |
| 合并实例 | 7 个顶点的四正则图，验证 22 与 01 顺序交换的情形 |

固定 $x_0$ 后，另一条回路上三个指定位置有 $3!$ 种次序，四个间隔有 $3^4$ 种余数组合。对每种组合，环长模三有两种选择使总长不被三整除，故共有 $3!\cdot 3^4\cdot 2=972$ 种状态。这里枚举的是余数与次序。任意段长的延拓、结构引理和还原原图的论证见正文。

## 编译文稿

需要 XeLaTeX、TikZ、Noto Serif CJK SC 与 Noto Sans CJK SC。使用带有 Latin Modern 字体的 TeX Live，在仓库根目录编译两次以更新书签。

~~~bash
xelatex -halt-on-error Eulerian-Strong-Majority.tex
xelatex -halt-on-error Eulerian-Strong-Majority.tex
~~~

## 参考文献

1. Sylwia Antoniuk, Magdalena Prorok and Nika Salia. [Strong Majority Edge-Coloring](https://arxiv.org/abs/2607.00212), Conjecture 5 (2026).
2. Rafał Kalinowski, Mateusz Kamyczura, Monika Pilśniak and Mariusz Woźniak. [Strong majority colorings of graphs](https://arxiv.org/abs/2605.23828), Proposition 21 (2026).
