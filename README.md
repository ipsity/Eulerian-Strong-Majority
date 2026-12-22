# 欧拉图的强多数边染色

[![CI](https://github.com/ipsity/Eulerian-Strong-Majority/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/ipsity/Eulerian-Strong-Majority/actions/workflows/ci.yml)
[![Code license](https://img.shields.io/badge/code-Apache--2.0-236a96)](LICENSE)
[![Manuscript license](https://img.shields.io/badge/text-CC%20BY%204.0-00665f)](LICENSES/CC-BY-4.0.txt)

**中文** · [English](README.en.md)　|　[中文论文](Eulerian-Strong-Majority.pdf) · [English PDF](Eulerian-Strong-Majority-en.pdf) · [Lean 证明](Majority.lean) · [命题与依赖复核](AUDIT.md)

**定理**　设 $G$ 为每个顶点的度数均为偶数的有限简单图。则存在至多使用三种颜色的边染色 $\varphi$，使每条边 $e=uv$ 和每种颜色 $i$ 都满足

$$
2\bigl|\{f\in E(G)\mid |\{u,v\}\cap f|=1,\ \varphi(f)=i\}\bigr|+2
\le d_G(u)+d_G(v).
$$

也就是说，在与 $e$ 相邻的**其他边**中，每种颜色至多占一半。这个限制也适用于 $e$ 自己的颜色。三角形的三条边必须两两异色，故上界 $3$ 最优。

这是 Antoniuk、Prorok 与 Salia 的[猜想 5](https://arxiv.org/pdf/2607.00212#page=3) 在有限简单图上的逐分量表述。仓库收录中英文手稿和通过 Lean 4 内核检查的证明。手稿尚未经过独立同行评审。

## 如何复核

安装 [elan](https://github.com/leanprover/elan) 和 Git 后，在仓库根目录执行。项目锁定 Lean 与 mathlib v4.24.0。第一条命令下载所需的 mathlib 缓存，可省略并从源代码编译。

~~~bash
lake exe cache get Mathlib.Combinatorics.SimpleGraph.Trails Mathlib.Tactic.FinCases Mathlib.Tactic.IntervalCases Mathlib.Data.Finset.Max Mathlib.Tactic.Ring
lake build
lake env lean Audit.lean
~~~

[Audit.lean](Audit.lean) 直接用 mathlib 的边集、端点交集和度数重述目标，并检查全偶度和闭欧拉迹两种入口。脚本会打印定理及其公理依赖，发现 `propext`、`Classical.choice` 和 `Quot.sound` 之外的公理就会报错。

| 想核对的问题 | 从哪里看 |
| --- | --- |
| 染色的定义域是否恰为实际边集 | [`edge_colouring`](Majority.lean) |
| 邻边计数是否与论文等价 | [`neighbourhood_size` 和 `strong_iff_weights`](Majority/Statement.lean)，[`paper_iff`](Majority.lean) |
| 是否预先假定了染色或可用的切分 | [`tour_colouring`](Majority/Easy.lean)，[`seven_cuts`](Majority/Cuts.lean) |
| 非连通图的递归为何终止 | [`even_edges`](Majority.lean) 只对边数严格更少的余图递归 |
| 三色是否最优 | [`triangle_sharp`](Majority/Statement.lean) 排除了三角形的两色染色 |

[GitHub Actions](https://github.com/ipsity/Eulerian-Strong-Majority/actions/workflows/ci.yml) 在推送到 `main`、提交或更新拉取请求时运行，也可手动触发。一个任务将 Lean 构建警告视为错误，并执行命题和公理审计。另一个任务运行 Python 检查并重新编译两份论文，发现缺字就会报错。成功编译的 PDF 随运行记录保存 14 天，可在 `manuscripts` 中下载。

## 证明思路

1. **沿欧拉回路配对。** 若能选出 $|E(G)|\bmod 3$ 个两两不相邻的二度点，就在经过这些点时保留颜色，在其他位置循环换色。这样每条边的邻边都能分成异色对。
2. **保留连通性。** 在剩余情形中，选择一个长度至少为四的环，使删去环边后含根的连通分量尽可能大。替换环的论证表明，余图仍连通，因而存在经过所有环上顶点的欧拉回路。
3. **选择切分。** 在环上取四个连续顶点，在另一条回路上各固定一次访问。通过模三分类和抽屉原理，证明至少有一种两点或三点切分落入七行表中。两点切分统一排序四段，故两条回路分别给出 **01 和 22** 或 **22 和 01** 时都使用第 3 行。
4. **逐段染色并合并。** 在切分处保留四度接合点，其余访问暂作二度副本。逐段选取三色周期，并验证每条边的邻边计数。每个副本的关联边中每色也至多占一半，所以合并回原图后条件仍成立。

手稿用抽屉原理和模三运算给出切分的完整论证。Lean 对其中一个有限的余数命题使用内核归约，对任意段长另作归纳证明。两种证明的极值对象和计数方式略有差别，见[复核说明](AUDIT.md)。

## 文稿与辅助检查

两份三页手稿共用 [patterns.tex](patterns.tex)。[verify.py](verify.py) 只需 Python 3 标准库，独立读取同一张表。运行 `python3 verify.py` 可以检查 972 种抽象切分状态、7 行共 34 段、672 个段长在 1 至 7 的拆分图，以及一个合并副本后的七顶点实例。Lean 证明不依赖脚本输出，也没有图规模或段长上限。

[中文源码](Eulerian-Strong-Majority.tex) 与 [English source](Eulerian-Strong-Majority-en.tex) 使用 XeLaTeX、TikZ 和 Latin Modern。中文还需要 Noto Serif CJK SC 与 Noto Sans CJK SC。每份文稿编译两遍以更新书签。

~~~bash
for file in Eulerian-Strong-Majority.tex Eulerian-Strong-Majority-en.tex
do
  xelatex -halt-on-error "$file"
  xelatex -halt-on-error "$file"
done
~~~

## 参考文献

1. Sylwia Antoniuk, Magdalena Prorok and Nika Salia. [Strong Majority Edge-Coloring](https://arxiv.org/abs/2607.00212), Conjecture 5 (2026).
2. Rafał Kalinowski, Mateusz Kamyczura, Monika Pilśniak and Mariusz Woźniak. [Strong majority colorings of graphs](https://arxiv.org/abs/2605.23828), Proposition 21 (2026).

## 授权与署名

本仓库按文件类型分别授权。

| 内容 | 许可证 |
| --- | --- |
| Lean 证明与审计代码、Python 脚本、构建配置和 CI | [Apache License 2.0](LICENSE) |
| 中英文论文的 PDF 和 TeX 源码、[构型表](patterns.tex)、两份 README 与[复核说明](AUDIT.md) | [CC BY 4.0 国际](LICENSES/CC-BY-4.0.txt) |

引用或改编文稿时，可使用以下署名，并注明所作修改。

> ipsity，《欧拉图的强多数边染色》，2026。[项目与原文](https://github.com/ipsity/Eulerian-Strong-Majority) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

第三方依赖、字体和引用文献各自保留原有的授权条款。
