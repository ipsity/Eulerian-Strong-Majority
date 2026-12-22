import Majority

/-!
# Statement and dependency checks / 命题及依赖复核

Run with `lake env lean Audit.lean` after `lake build`.
先运行 `lake build`，再运行 `lake env lean Audit.lean`。

Both examples state the target using only Lean and mathlib definitions.
两个例子的命题均只用 Lean 与 mathlib 的定义，染色的定义域是实际边集。
-/

section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

-- All degrees even, with no connectedness assumption / 所有顶点度数为偶数，允许不连通。
example (h : ∀ x, Even (G.degree x)) :
    ∃ c : ↥G.edgeFinset → Fin 3, ∀ x y, G.Adj x y → ∀ i : Fin 3,
      2 * (G.edgeFinset.attach.filter fun e =>
        (({x,y} : Finset V) ∩ e.val.toFinset).card = 1 ∧ c e = i).card + 2 ≤
        G.degree x + G.degree y :=
  Majority.edge_colouring G h

-- The Euler-tour formulation / 直接从一条闭欧拉迹出发。
example {r : V} (p : G.Walk r r) (h : p.IsEulerian) :
    ∃ c : ↥G.edgeFinset → Fin 3, ∀ x y, G.Adj x y → ∀ i : Fin 3,
      2 * (G.edgeFinset.attach.filter fun e =>
        (({x,y} : Finset V) ∩ e.val.toFinset).card = 1 ∧ c e = i).card + 2 ≤
        G.degree x + G.degree y :=
  Majority.edge_colouring G (fun _ => h.even_degree_iff.mpr (fun ne => (ne rfl).elim))

end

#print Majority.Statement
#print Majority.Strong
#print Majority.neighbours
#check Majority.neighbourhood_size
#check Majority.strong_iff_weights
#check Majority.paper_iff
#check Majority.edge_colouring
#check Majority.of_euler_tour
#check Majority.triangle_sharp
#print axioms Majority.conjecture5
#print axioms Majority.eulerian_strong_majority
#print axioms Majority.paper_form
#print axioms Majority.edge_colouring
#print axioms Majority.of_euler_tour
#print axioms Majority.triangle_sharp

-- Fail on any extra axiom anywhere in these proofs, even through imports.
-- 递归检查证明依赖，出现白名单外的公理即报错，包括从其他模块引入的公理。
open Lean in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``Majority.conjecture5, ``Majority.eulerian_strong_majority,
      ``Majority.paper_form, ``Majority.edge_colouring, ``Majority.of_euler_tour,
      ``Majority.neighbourhood_size, ``Majority.strong_iff_weights,
      ``Majority.paper_iff, ``Majority.triangle_sharp] do
    for ax in (← Lean.collectAxioms decl) do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
