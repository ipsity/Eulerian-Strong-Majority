# Strong majority edge-colorings of Eulerian graphs

[![CI](https://github.com/ipsity/Eulerian-Strong-Majority/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/ipsity/Eulerian-Strong-Majority/actions/workflows/ci.yml)
[![Code license](https://img.shields.io/badge/code-Apache--2.0-236a96)](LICENSE)
[![Manuscript license](https://img.shields.io/badge/text-CC%20BY%204.0-00665f)](LICENSES/CC-BY-4.0.txt)

[中文](README.md) · **English**　|　[English PDF](Eulerian-Strong-Majority-en.pdf) · [中文论文](Eulerian-Strong-Majority.pdf) · [Lean proof](Majority.lean) · [Statement and dependency audit](AUDIT.md#english)

**Theorem.** Every finite simple graph $G$ in which all degrees are even admits an edge-coloring $\varphi$ with at most three colors such that for every edge $e=uv$ and every color $i$,

$$
2\bigl|\{f\in E(G)\mid |\{u,v\}\cap f|=1,\ \varphi(f)=i\}\bigr|+2
\le d_G(u)+d_G(v).
$$

In other words, each color accounts for at most half of the **other edges** meeting $e$. This includes the color of $e$ itself. All three edges of a triangle must have distinct colors, so the bound is sharp.

This is the componentwise form of [Conjecture 5 of Antoniuk, Prorok and Salia](https://arxiv.org/pdf/2607.00212#page=3) for finite simple graphs. The repository contains English and Chinese manuscripts and a proof checked by the Lean 4 kernel. The manuscripts have not undergone independent peer review.

## Reproducing the checks

With [elan](https://github.com/leanprover/elan) and Git installed, run these commands in the repository root. The project pins Lean and mathlib to v4.24.0. The first command fetches the required mathlib cache. Omit it to build from source.

~~~bash
lake exe cache get Mathlib.Combinatorics.SimpleGraph.Trails Mathlib.Tactic.FinCases Mathlib.Tactic.IntervalCases Mathlib.Data.Finset.Max Mathlib.Tactic.Ring
lake build
lake env lean Audit.lean
~~~

[Audit.lean](Audit.lean) restates the target with mathlib's edge set, endpoint intersection and degrees. It checks both the even-degree and the closed Euler-tour formulations. It prints the statements and axiom dependencies and fails if a checked proof depends on any axiom outside `propext`, `Classical.choice` and `Quot.sound`.

| Question | Where to look |
| --- | --- |
| Is the domain of the coloring exactly the edge set? | [`edge_colouring`](Majority.lean) |
| Does the count agree with the paper? | [`neighbourhood_size` and `strong_iff_weights`](Majority/Statement.lean), [`paper_iff`](Majority.lean) |
| Does the proof assume a coloring or the existence of a good cut? | [`tour_colouring`](Majority/Easy.lean), [`seven_cuts`](Majority/Cuts.lean) |
| Why does the recursion on components terminate? | [`even_edges`](Majority.lean) recurses on a remainder with strictly fewer edges. |
| Is the constant sharp? | [`triangle_sharp`](Majority/Statement.lean) rules out a two-color palette for the triangle. |

[GitHub Actions](https://github.com/ipsity/Eulerian-Strong-Majority/actions/workflows/ci.yml) runs on pushes to `main`, on pull requests and on manual dispatch. One job treats Lean build warnings as errors and audits the theorem statements and axioms. Another runs the Python checks, rebuilds both manuscripts and fails on missing glyphs. The two PDFs are available for 14 days in the `manuscripts` artifact.

## Proof outline

1. **Pair neighbors along an Euler tour.** In each nontrivial component $G$, if there are $|E(G)|\bmod 3$ independent degree-two vertices, keep the color at their visits and advance by one modulo three elsewhere. The neighbors of each edge then split into pairs of different colors.
2. **Preserve connectivity.** In the remaining cases, choose a cycle of length at least four that maximizes the order of the root component after its edges are removed. A replacement argument shows that the remainder is connected. It has an Euler tour meeting every vertex of the cycle.
3. **Choose the cuts.** Mark four consecutive vertices on the cycle and choose a visit to each on the other tour. At least one two- or three-point cut fits the seven-row table. For two-point cuts we sort all four segments together, so both orders of the residue pairs **01 and 22** give row 3.
4. **Color and merge.** Keep a degree-four junction at each cut and treat other visits as degree-two copies. Choose a three-color period for each segment. The neighborhood bound holds in the split graph, and the incident edges at every copy also satisfy the half bound. Merging copies therefore preserves the inequality.

The manuscripts prove the cutting lemma by the pigeonhole principle and modular arithmetic. Lean uses kernel reduction for one finite arithmetic lemma and induction for arbitrary segment lengths. The [audit](AUDIT.md#english) explains the differences in the extremal argument and in the counting method.

## Manuscripts and supplementary checks

The two three-page manuscripts share [patterns.tex](patterns.tex). Run `python3 verify.py` to have the [standard-library Python script](verify.py) check 972 abstract cut states, 34 segments across seven rows, 672 split graphs with segment lengths from 1 to 7, and a seven-vertex example after merging. The Lean proof is independent of the script and has no graph-size or segment-length bound.

The [English](Eulerian-Strong-Majority-en.tex) and [Chinese](Eulerian-Strong-Majority.tex) sources use XeLaTeX, TikZ and Latin Modern. The Chinese text also requires Noto Serif CJK SC and Noto Sans CJK SC. Compile each twice for the PDF bookmarks.

~~~bash
for file in Eulerian-Strong-Majority.tex Eulerian-Strong-Majority-en.tex
do
  xelatex -halt-on-error "$file"
  xelatex -halt-on-error "$file"
done
~~~

## References

1. Sylwia Antoniuk, Magdalena Prorok and Nika Salia. [Strong Majority Edge-Coloring](https://arxiv.org/abs/2607.00212), Conjecture 5 (2026).
2. Rafał Kalinowski, Mateusz Kamyczura, Monika Pilśniak and Mariusz Woźniak. [Strong majority colorings of graphs](https://arxiv.org/abs/2605.23828), Proposition 21 (2026).

## Licensing and attribution

The license depends on the file type.

| Material | License |
| --- | --- |
| Lean proofs and audit code, Python scripts, build configuration and CI | [Apache License 2.0](LICENSE) |
| English and Chinese manuscripts in PDF and TeX, the [pattern table](patterns.tex), both READMEs and the [audit notes](AUDIT.md) | [CC BY 4.0 International](LICENSES/CC-BY-4.0.txt) |

Suggested credit for the manuscripts and documentation follows. Please indicate any changes when adapting the material.

> ipsity, *Strong majority edge-colorings of Eulerian graphs*, 2026. [Project and original manuscripts](https://github.com/ipsity/Eulerian-Strong-Majority) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

Third-party dependencies, fonts and cited works retain their respective terms.
