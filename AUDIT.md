# 命题与证明依赖复核 · Statement and dependency audit

[中文](#中文) · [English](#english) · [Audit.lean](Audit.lean) · [Majority.lean](Majority.lean)

## 中文

### 1. 核对原命题

对照 Antoniuk、Prorok 与 Salia 的 [arXiv:2607.00212v1 第 1 页](https://arxiv.org/pdf/2607.00212v1#page=1)及[第 3 页猜想 5](https://arxiv.org/pdf/2607.00212v1#page=3)。本项目的范围为有限、无向、无自环、无重边的图。若“欧拉图”要求连通，逐个处理含边分量即可得到全偶度版本。反过来，闭欧拉迹保证各点度数为偶数。孤立点没有需要检验的边。

建议先读 [`edge_colouring`](Majority.lean)。它的陈述只使用 Lean 和 mathlib 对象。令 $n_i(uv)$ 为与 $uv$ 恰好共享一个端点且颜色为 $i$ 的边数。

| 原命题中的量 | Lean 表达 | 核对要点 |
| --- | --- | --- |
| 有限简单图 | `[Fintype V]` 和 `G : SimpleGraph V` | 顶点数任意。相等性和邻接的可判定实例可由经典逻辑提供。 |
| 偶度条件 | `∀ x, Even (G.degree x)` | 无最小度、连通性或边数模三限制。 |
| 存在一个统一的染色 | `∃ c : ↥G.edgeFinset → Fin 3` | 先选染色，再量化边和颜色。允许有颜色未使用。 |
| 每条边、每种颜色 | `∀ x y, G.Adj x y → ∀ i : Fin 3` | 包括目标边自身的颜色。 |
| 恰好共享一个端点 | `(({x,y} : Finset V) ∩ e.val.toFinset).card = 1` | 只遍历实际边。目标边与自己交于两个端点，自动排除。 |
| $n_i(uv)\le (d(u)+d(v))/2-1$ | `2 * … .card + 2 ≤ G.degree x + G.degree y` | 乘二移项避免自然数除法和截断减法。 |

`edgeFinset.attach` 为每条边附上属于边集的证明，基数不变。中间引理先给全部无序点对赋色，`edge_colouring` 最终把染色限制到实际边集。[Audit.lean](Audit.lean) 用全偶度条件和 mathlib 的 `p.IsEulerian` 闭迹条件分别重述并证明上表的结论。

### 2. 从计数等价到存在性

设 $d_i(v)$ 为顶点 $v$ 的颜色 $i$ 关联边数，$\delta$ 在 $c(uv)=i$ 时取 $1$，否则取 $0$。简单性保证只有 $uv$ 会同时在两端被计数。因此

$$
n_i(uv)=d_i(u)+d_i(v)-2\delta,\qquad |N(uv)|=d(u)+d(v)-2.
$$

令 $w_i(v)=d(v)-2d_i(v)$，则所需不等式等价于

$$
2(1-2\delta)\le w_i(u)+w_i(v).
$$

[`double_count`、`neighbourhood_size` 和 `strong_iff_weights`](Majority/Statement.lean) 对**给定染色**证明这些关系。[`one_endpoint` 和 `paper_iff`](Majority.lean) 再将开邻域与交集判据对应起来。这些等价本身不能产生染色。存在性由下列独立步骤给出。

1. [`loop_through` 与 `Based.extend`](Majority/Walk.lean) 用奇偶性构造并拼接闭迹。[`high_ring`](Majority/High.lean)、[`replacement`](Majority/Replace.lean) 和 [`decomposition`](Majority/Decompose.lean) 只用图的结构，推出所需分解。手稿最大化删环后含根分量的顶点数。Lean 保留一个长环，最大化与它边不交的含根闭迹的边数。若尚有余边，就能直接延长闭迹，或先替换长环再延长。
2. [`seven_cuts`](Majority/Cuts.lean) 证明**存在**一种切分落入表中。特殊情形 $(p,q)=(1,0)$ 由 `pigeon` 用第四个位置处理。其余情形由 `arithmetic` 对 $(p,u,v,w)\in\{0,1,2\}^4$ 的 81 种取值做内核归约。`lift_perm` 把余数的排列落实到实际各段。
3. [`segment`](Majority/Segment.lean) 从单边段起按内部访问列表归纳。每对异色进出边对每种颜色的权重贡献都非负。`Tile.join` 累加各段，[`solveFour` 和 `solveSix`](Majority/Table.lean) 核对每一行的端点贡献，`Tile.finish` 得到实际权重上的不等式。这是在原顶点上实现手稿拆点与合并计数的方式。
4. [`tour_colouring`](Majority/Easy.lean) 合并单回路情形和七行构造。[`even_edges`](Majority.lean) 以空边集为基例，从非空图中取出一条非空、边数最大的含根闭迹 $K$。剩余边集 $D$ 仍全偶度，且与 $K$ 不共享正度顶点，否则可以拼接延长。$K$ 由 `tour_colouring` 直接染色。递归调用仅用于 $D$，Lean 核验 $|D|=|E(G)|-|K|<|E(G)|$。

所以最终定理的假设中没有染色、切分证书或猜想的实例。`conjecture5 : Statement` 是上述定理的推论。仅有 `Statement → Statement` 无法满足 [Audit.lean](Audit.lean) 中直接从图的条件出发的目标。另有 [`triangle_sharp`](Majority/Statement.lean) 证明三角形全偶度且两色不足。

### 3. 如何复查

按 [README](README.md) 构建后运行 `lake env lean Audit.lean`。`#print axioms` 显示主定理只依赖 `propext`、`Classical.choice` 和 `Quot.sound`。`Lean.collectAxioms` 递归检查依赖并拒绝额外公理，包括占位证明引入的 `sorryAx`。检查覆盖命题翻译、存在性和最优性。Python 的有限测试不参与 Lean 证明。内核检查的对象是所列形式化命题及其证明，手稿的文字对应关系和研究优先权仍需分别判断。

## English

### 1. Matching the source statement

Compare the [definition on page 1](https://arxiv.org/pdf/2607.00212v1#page=1) and [Conjecture 5 on page 3](https://arxiv.org/pdf/2607.00212v1#page=3) of Antoniuk, Prorok and Salia, arXiv:2607.00212v1. This project concerns finite, undirected, simple graphs. Under the convention that Eulerian graphs are connected, applying the result in each component containing an edge gives the all-even version. Conversely, a closed Euler tour implies even degrees. Isolated vertices impose no edge conditions.

Start with [`edge_colouring`](Majority.lean). Its statement uses only Lean and mathlib objects. Let $n_i(uv)$ count the edges of color $i$ meeting $uv$ in exactly one endpoint.

| Mathematical object | Lean expression | What to check |
| --- | --- | --- |
| Finite simple graph | `[Fintype V]` and `G : SimpleGraph V` | There is no order bound. Classical logic supplies decidable equality and adjacency if needed. |
| Even degrees | `∀ x, Even (G.degree x)` | No minimum degree, connectivity or congruence restriction. |
| A single coloring | `∃ c : ↥G.edgeFinset → Fin 3` | The coloring is chosen before the edge and color. Unused colors are allowed. |
| Every edge and color | `∀ x y, G.Adj x y → ∀ i : Fin 3` | The color of the tested edge is included. |
| One common endpoint | `(({x,y} : Finset V) ∩ e.val.toFinset).card = 1` | Only actual edges are counted. The edge itself shares two endpoints with itself and is excluded. |
| $n_i(uv)\le (d(u)+d(v))/2-1$ | `2 * … .card + 2 ≤ G.degree x + G.degree y` | Clearing denominators avoids integer division and truncated subtraction. |

`edgeFinset.attach` equips each edge with a proof of membership without changing the cardinality. Intermediate lemmas assign colors to all unordered pairs. The theorem `edge_colouring` restricts that function to the actual edges. [Audit.lean](Audit.lean) derives the displayed target directly from even degrees and, separately, from mathlib's `p.IsEulerian` for a closed walk.

### 2. From a counting equivalence to existence

Write $d_i(v)$ for the number of edges of color $i$ incident with $v$. Let $\delta=1$ if $c(uv)=i$ and $\delta=0$ otherwise. Simplicity ensures that $uv$ is the only edge counted at both endpoints. Thus

$$
n_i(uv)=d_i(u)+d_i(v)-2\delta,\qquad |N(uv)|=d(u)+d(v)-2.
$$

With $w_i(v)=d(v)-2d_i(v)$, the required bound becomes

$$
2(1-2\delta)\le w_i(u)+w_i(v).
$$

[`double_count`, `neighbourhood_size` and `strong_iff_weights`](Majority/Statement.lean) prove these facts for a **given coloring**. [`one_endpoint` and `paper_iff`](Majority.lean) connect the open neighborhood with the intersection test. These equivalences alone do not produce a coloring. Existence is proved independently as follows.

1. [`loop_through` and `Based.extend`](Majority/Walk.lean) use parity to construct and splice closed trails. [`high_ring`](Majority/High.lean), [`replacement`](Majority/Replace.lean) and [`decomposition`](Majority/Decompose.lean) use only graph structure. The manuscripts maximize the number of vertices in the root component after deleting a cycle. Lean reserves a long cycle and maximizes the number of edges of a rooted closed trail disjoint from that cycle. Any leftover edge set permits an extension, either directly or after replacing the reserved cycle.
2. [`seven_cuts`](Majority/Cuts.lean) proves that **some** cut fits the table. For $(p,q)=(1,0)$, `pigeon` uses a fourth position. For the other cases, `arithmetic` uses kernel reduction on the 81 possible tuples $(p,u,v,w)\in\{0,1,2\}^4$. The lemma `lift_perm` lifts permutations of residues to permutations of actual segments.
3. [`segment`](Majority/Segment.lean) starts with a single edge and inducts on the list of internal visits. Each pair of differently colored edges contributes a nonnegative weight for every color. `Tile.join` combines segments, [`solveFour` and `solveSix`](Majority/Table.lean) check the endpoint contributions in each row, and `Tile.finish` obtains the inequality for the actual weight. This implements the manuscripts' splitting and merging count directly at the original vertices.
4. [`tour_colouring`](Majority/Easy.lean) combines the one-tour cases and the seven rows. [`even_edges`](Majority.lean) takes the empty edge set as its base case. Otherwise it removes a nonempty rooted closed trail $K$ of maximum size. The remainder $D$ has even degrees and shares no positive-degree vertex with $K$, since such a vertex would allow an extension. The proof colors $K$ directly by `tour_colouring`. Its only recursive call concerns $D$, with $|D|=|E(G)|-|K|<|E(G)|$ checked by Lean.

The final hypotheses contain no coloring, cut certificate or instance of the conjecture. The declaration `conjecture5 : Statement` follows from the theorem. A proof of `Statement → Statement` alone could not discharge the graph-based targets in [Audit.lean](Audit.lean). Independently, [`triangle_sharp`](Majority/Statement.lean) establishes even degrees and the impossibility of a two-color palette for the triangle.

### 3. Reproducing the audit

Build as in the [README](README.en.md) and run `lake env lean Audit.lean`. The output of `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound` for the main theorem. The check using `Lean.collectAxioms` inspects transitive dependencies and rejects any additional axiom, including `sorryAx` from a placeholder proof. It covers the statement translations, existence and sharpness. The Python checks play no role in the proof. The kernel verifies the formal propositions and their proofs. The correspondence with the prose and any questions of research priority require separate judgment.
