import Majority.Basic

/-! # Translation to the paper's definition / 与原文定义的等价性 -/
namespace Majority
open SimpleGraph Multiset
variable {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
lemma simple_graph : Simple G.edgeFinset.val := by
  refine ⟨G.edgeFinset.nodup, ?_⟩
  intro x y h
  exact ((G.mem_edgeSet).mp (mem_edgeFinset.mp h)).ne

lemma deg_graph (v : V) : deg G.edgeFinset.val v = G.degree v := by
  rw [deg, countP_eq_card_filter, ← Finset.filter_val, ← card_incidenceFinset_eq_degree,
      incidenceFinset_eq_filter]
  rfl

lemma double_count {x y : V} (h : G.Adj x y) (P : Sym2 V → Prop) [DecidablePred P] :
    G.edgeFinset.val.countP (fun e => x ∈ e ∧ P e) +
    G.edgeFinset.val.countP (fun e => y ∈ e ∧ P e) =
    ((neighbours G x y).filter P).card + if P s(x,y) then 2 else 0 := by
  let X := G.edgeFinset.filter (fun e => x ∈ e ∧ P e)
  let Y := G.edgeFinset.filter (fun e => y ∈ e ∧ P e)
  have he : s(x,y) ∈ G.edgeFinset := mem_edgeFinset.mpr (G.mem_edgeSet.mpr h)
  have u : X ∪ Y = (insert s(x,y) (neighbours G x y)).filter P := by
    ext e
    by_cases t : e = s(x,y)
    · subst e; simp [X, Y, he]
    · simp only [X, Y, neighbours, Finset.mem_union, Finset.mem_filter, Finset.mem_insert]
      tauto
  have i : X ∩ Y = ({s(x,y)} : Finset _).filter P := by
    ext e
    have ht := Sym2.mem_and_mem_iff (z := e) h.ne
    have hh : e = s(x,y) → e ∈ G.edgeFinset := by rintro rfl; exact he
    simp only [X, Y, Finset.mem_inter, Finset.mem_filter, Finset.mem_singleton]
    tauto
  have ne : s(x,y) ∉ (neighbours G x y).filter P := by simp [neighbours]
  rw [countP_eq_card_filter, countP_eq_card_filter, ← Finset.filter_val, ← Finset.filter_val]
  change X.card + Y.card = _
  rw [← Finset.card_union_add_card_inter, u, i, Finset.filter_insert]
  by_cases hp : P s(x,y)
  · simp [hp, Finset.card_insert_of_notMem ne, Finset.filter_singleton]
  · simp [hp, Finset.filter_singleton]

theorem neighbourhood_size {x y : V} (h : G.Adj x y) :
    (neighbours G x y).card + 2 = G.degree x + G.degree y := by
  rw [← deg_graph G, ← deg_graph G, deg, deg]
  simpa using (double_count G h (fun _ => True)).symm

theorem strong_iff_weights (c : Paint V) :
    Strong G c ↔ Valid G.edgeFinset.val c (weight G.edgeFinset.val c) := by
  have eq (x y : V) (h : G.Adj x y) (k : Color) :
      2 * ((neighbours G x y).filter fun e => c e = k).card ≤ (neighbours G x y).card ↔
      2 * sign (c s(x,y)) k ≤ weight G.edgeFinset.val c x k + weight G.edgeFinset.val c y k := by
    have hh := neighbourhood_size G h
    have hp := double_count G h (fun e => c e = k)
    simp only [weight, deg_graph, sign]
    split <;> split_ifs at hp <;> omega
  constructor
  · intro H x y he k
    have h := G.mem_edgeSet.mp (mem_edgeFinset.mp he)
    exact (eq _ _ h _).mp (H _ _ h k)
  · intro H x y h k
    exact (eq _ _ h _).mpr (H _ _ (mem_edgeFinset.mpr (G.mem_edgeSet.mpr h)) k)

/-- The constant cannot be decreased to two / 三角形排除两色上界。 -/
theorem triangle_sharp :
    let T := (⊤ : SimpleGraph (Fin 3))
    (∀ v, Even (T.degree v)) ∧ ¬∃ c : Sym2 (Fin 3) → Fin 2, Strong T c := by
  let T := (⊤ : SimpleGraph (Fin 3))
  refine ⟨?_, ?_⟩
  · intro v
    simp
  · rintro ⟨c,h⟩
    have diff (x y : Fin 3) (a b : Sym2 (Fin 3)) (adj : T.Adj x y)
        (ab : a ≠ b) (pair : neighbours T x y = {a,b}) : c a ≠ c b := by
      intro bad
      have ht := h x y adj (c b)
      rw [pair] at ht
      simp [Finset.filter_insert, Finset.filter_singleton, bad, ab] at ht
    have h₁ := diff 0 1 s(1,2) s(0,2) (by decide) (by decide) (by decide)
    have h₂ := diff 1 2 s(0,1) s(0,2) (by decide) (by decide) (by decide)
    have h₃ := diff 0 2 s(0,1) s(1,2) (by decide) (by decide) (by decide)
    omega

end Majority
