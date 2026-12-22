import Majority.Statement
import Majority.Easy

/-!
# Strong majority edge-colouring of Eulerian graphs
# 欧拉图的强多数边染色

The main result is `Majority.eulerian_strong_majority`.
The hypotheses are finiteness, simplicity and even degrees. No tour, split,
colouring certificate, or case of the conjecture is assumed.
主定理只要求有限简单图与全偶度数。欧拉回路、切分和染色均在证明中得到。
-/

namespace Majority
open Multiset
variable {V : Type*} [DecidableEq V] {G H : Edges V} {v : V}

lemma weight_absent (zero : deg G v = 0) (c : Paint V) (k : Color) : weight G c v k = 0 := by
  have h : G.countP (fun e => v ∈ e ∧ c e = k) = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro pos
    obtain ⟨e,he,hv,_⟩ := countP_pos.mp pos
    have : 0 < deg G v := countP_pos.mpr ⟨e,he,hv⟩
    omega
  simp [weight,zero,h]

lemma components (hs : Simple (G+H)) (g : Solved G) (h : Solved H)
    (dis : ∀ v, 0 < deg G v → 0 < deg H v → False) : Solved (G+H) := by
  obtain ⟨c,vc⟩ := g
  obtain ⟨d,vd⟩ := h
  obtain ⟨f,hf,vf⟩ := paste hs c d
  refine ⟨f,?_⟩
  rw [hf]
  apply vf
  · intro x y e k
    have hx := Nat.eq_zero_of_not_pos (dis x (deg_pos.mpr ⟨_,e⟩))
    have hy := Nat.eq_zero_of_not_pos (dis y (deg_pos.mpr ⟨_,back e⟩))
    simpa only [Pi.add_apply,weight_absent hx d,weight_absent hy d,add_zero] using vc x y e k
  · intro x y e k
    have hx : deg G x = 0 := Nat.eq_zero_of_not_pos
      (fun p => dis x p (deg_pos.mpr ⟨_,e⟩))
    have hy : deg G y = 0 := Nat.eq_zero_of_not_pos
      (fun p => dis y p (deg_pos.mpr ⟨_,back e⟩))
    simpa only [Pi.add_apply,weight_absent hx c,weight_absent hy c,zero_add] using vd x y e k

lemma even_edges [Fintype V] {G : Edges V} (hs : Simple G) (e : Euler G) : Solved G := by
  by_cases empty : G = 0
  · subst G
    exact ⟨fun _ => 0, fun x y h => by simp at h⟩
  obtain ⟨a,ha⟩ := nonzero_vertex empty
  obtain ⟨l,le⟩ := loop_through hs e ha
  let P (K : Edges V) := K ≤ G ∧ Based a K
  obtain ⟨K,⟨kle,b⟩,mx⟩ := maximize P card G.card
    ⟨_,le,.inr ⟨l,rfl⟩⟩ (fun _ h => card_le_card h.1)
  have pos : 0 < K.card := lt_of_lt_of_le (by simp : 0 < (path a l a).card)
    (mx _ ⟨le,.inr ⟨l,rfl⟩⟩)
  have t : Tour K := by
    rcases b with eq|⟨m,hm⟩
    · simp [eq] at pos
    exact ⟨a,m,hm⟩
  obtain ⟨D,eq⟩ := Multiset.le_iff_exists_add.mp kle
  have sd : Simple (K+D) := eq ▸ hs
  have ed := Euler.sub (G := K) (H := D) (eq ▸ e) (b.even sd.left)
  have smaller : D.card < G.card := by rw [eq,card_add]; omega
  have sol := even_edges sd.right ed
  rw [eq]
  refine components sd (tour_colouring sd.left t) sol ?_
  intro x hk hd
  obtain ⟨J,bj,grow,le'⟩ := b.extend sd.left ed sd.right (.inr hk) hd
  exact grow.not_ge (mx J ⟨le'.trans eq.ge,bj⟩)
termination_by G.card
decreasing_by exact smaller

/-- Conjecture 5, in the equivalent componentwise form.
猜想 5 的逐分量等价表述。 -/
theorem eulerian_strong_majority [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : ∀ v, Even (G.degree v)) : ∃ c : Paint V, Strong G c := by
  have e : Euler G.edgeFinset.val := by
    intro v
    rw [deg_graph G]
    exact h v
  obtain ⟨c,hc⟩ := even_edges (simple_graph G) e
  exact ⟨c,(strong_iff_weights G c).mpr hc⟩

theorem conjecture5 : Statement := by
  intro U instV instEq G instAdj h
  exact eulerian_strong_majority G h

/-- Literal endpoint-intersection test used in the source paper.
原文的恰交于一个端点的判据。 -/
lemma one_endpoint {a b : V} (ne : a ≠ b) (e : Sym2 V) :
    (({a,b} : Finset V) ∩ e.toFinset).card = 1 ↔ e ≠ s(a,b) ∧ (a ∈ e ∨ b ∈ e) := by
  have both := Sym2.mem_and_mem_iff (z := e) ne
  by_cases ha : a ∈ e
  · by_cases hb : b ∈ e
    · have eq : ({a,b} : Finset V) ∩ e.toFinset = {a,b} := by
        apply Finset.inter_eq_left.mpr
        intro x h; simp at h
        rcases h with rfl|rfl <;> simpa
      rw [eq,Finset.card_pair ne]
      have same := both.mp ⟨ha,hb⟩
      simp [same]
    · have eq : ({a,b} : Finset V) ∩ e.toFinset = {a} := by
        ext v; simp; grind
      rw [eq,Finset.card_singleton]
      tauto
  · by_cases hb : b ∈ e
    · have eq : ({a,b} : Finset V) ∩ e.toFinset = {b} := by
        ext v; simp; grind
      rw [eq,Finset.card_singleton]
      tauto
    · have eq : ({a,b} : Finset V) ∩ e.toFinset = ∅ := by
        ext v; simp; grind
      simp [eq,ha,hb]

theorem paper_iff [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (c : Sym2 V → Fin 3) :
    Strong G c ↔ ∀ x y, G.Adj x y → ∀ i : Fin 3,
      2 * (G.edgeFinset.filter fun e =>
        (({x,y} : Finset V) ∩ e.toFinset).card = 1 ∧ c e = i).card + 2 ≤
        G.degree x + G.degree y := by
  unfold Strong
  refine forall_congr' (fun x => forall_congr' (fun y => forall_congr' (fun h =>
    forall_congr' (fun i => ?_))))
  rw [← neighbourhood_size G h]
  simp only [one_endpoint h.ne,neighbours,Finset.filter_filter,add_le_add_iff_right]

/-- No project-specific predicate appears in the type of this theorem.
下面的定理陈述只用标准库和 mathlib 的对象。 -/
theorem paper_form [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : ∀ x, Even (G.degree x)) :
    ∃ c : Sym2 V → Fin 3, ∀ x y, G.Adj x y → ∀ i : Fin 3,
      2 * (G.edgeFinset.filter fun e =>
        (({x,y} : Finset V) ∩ e.toFinset).card = 1 ∧ c e = i).card + 2 ≤
        G.degree x + G.degree y := by
  obtain ⟨c,hc⟩ := eulerian_strong_majority G h
  exact ⟨c,(paper_iff G c).mp hc⟩

/-- Direct specialization to a closed Eulerian walk / 从闭欧拉迹直接得到结论。 -/
theorem of_euler_tour [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : V} {p : G.Walk r r} (h : p.IsEulerian) : ∃ c : Sym2 V → Fin 3, Strong G c :=
  eulerian_strong_majority G (fun _ => h.even_degree_iff.mpr (fun ne => (ne rfl).elim))

/-- The colour function has domain exactly E(G), including when E(G) is empty.
染色的定义域恰为实际边集，允许空边集。 -/
theorem edge_colouring [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : ∀ x, Even (G.degree x)) :
    ∃ c : ↥G.edgeFinset → Fin 3, ∀ x y, G.Adj x y → ∀ i : Fin 3,
      2 * (G.edgeFinset.attach.filter fun e =>
        (({x,y} : Finset V) ∩ e.val.toFinset).card = 1 ∧ c e = i).card + 2 ≤
        G.degree x + G.degree y := by
  obtain ⟨c,hc⟩ := paper_form G h
  refine ⟨fun e => c e.val, ?_⟩
  intro x y adj i
  rw [Finset.filter_attach (fun e : Sym2 V =>
    (({x,y} : Finset V) ∩ e.toFinset).card = 1 ∧ c e = i), Finset.card_map, Finset.card_attach]
  exact hc x y adj i

end Majority
