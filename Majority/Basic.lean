import Mathlib.Combinatorics.SimpleGraph.Trails
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-! # The statement and the local counting identity / 命题与局部计数恒等式 -/

set_option linter.unusedSectionVars false
namespace Majority
open Multiset
abbrev Color := Fin 3
abbrev Edges (V : Type*) := Multiset (Sym2 V)
abbrev Paint (V : Type*) := Sym2 V → Color
variable {V : Type*} [DecidableEq V]

/-- An open edge neighbourhood contains every other edge sharing an endpoint.
边的开邻域只含与其相邻的其他边。 -/
def neighbours (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (x y : V) :=
  G.edgeFinset.filter fun e => e ≠ s(x,y) ∧ (x ∈ e ∨ y ∈ e)

/-- The colour is tested for every palette entry, including the edge's own colour.
对每种颜色分别检验，包括目标边本身的颜色。 -/
def Strong {C : Type*} [DecidableEq C] (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj] (c : Sym2 V → C) : Prop :=
  ∀ x y, G.Adj x y → ∀ k, 2 * ((neighbours G x y).filter fun e => c e = k).card ≤
    (neighbours G x y).card

def Statement : Prop :=
  ∀ (U : Type) [Fintype U] [DecidableEq U] (G : SimpleGraph U) [DecidableRel G.Adj],
    (∀ x, Even (G.degree x)) → ∃ c : Paint U, Strong G c

structure Simple (G : Edges V) : Prop where
  nd : G.Nodup
  ne : ∀ {x y}, s(x,y) ∈ G → x ≠ y

variable {G H K : Edges V} {x y z : V}

lemma Simple.sub (h : Simple G) (l : H ≤ G) : Simple H :=
  ⟨nodup_of_le l h.nd, fun {_ _} e => h.ne (mem_of_le l e)⟩

lemma Simple.left (h : Simple (G + H)) : Simple G := h.sub (Multiset.le_add_right _ _)
lemma Simple.right (h : Simple (G + H)) : Simple H := h.sub (Multiset.le_add_left _ _)

lemma Simple.sep (h : Simple (G + H)) {e : Sym2 V} (a : e ∈ G) (b : e ∈ H) : False :=
  disjoint_left.mp (nodup_add.mp h.nd).2.2 a b

def edge (a b : V) : Edges V := {s(a,b)}

lemma edge_comm (x y : V) : edge x y = edge y x := by unfold edge; rw [Sym2.eq_swap]
@[simp] lemma mem_edge {e : Sym2 V} : e ∈ edge x y ↔ e = s(x,y) := mem_singleton
@[simp] lemma card_edge : (edge x y).card = 1 := card_singleton _
@[simp] lemma edge_le : edge x y ≤ G ↔ s(x,y) ∈ G := singleton_le

def deg (G : Edges V) (x : V) : ℕ := G.countP (x ∈ ·)
def Euler (G : Edges V) := ∀ x, Even (deg G x)
@[simp] lemma deg_zero : deg 0 x = 0 := by simp [deg]
@[simp] lemma deg_add : deg (G+H) x = deg G x + deg H x := countP_add _ _ _
@[simp] lemma deg_edge : deg (edge x y) z = if z = x ∨ z = y then 1 else 0 := by
  by_cases h : z = x ∨ z = y <;> simp [edge, deg, Sym2.mem_iff, h, countP_eq_card_filter, Multiset.filter_singleton]
lemma deg_pos : 0 < deg G x ↔ ∃ y, s(x,y) ∈ G := by
  rw [deg, countP_pos]
  constructor
  · rintro ⟨e,h,hx⟩
    induction e using Sym2.ind with
    | _ u v =>
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact ⟨_,h⟩
      · exact ⟨_,Sym2.eq_swap ▸ h⟩
  · rintro ⟨y,h⟩
    exact ⟨_,h,Sym2.mem_iff.mpr (.inl rfl)⟩

lemma deg_le (h : H ≤ G) (x : V) : deg H x ≤ deg G x := by
  obtain ⟨t,rfl⟩ := Multiset.le_iff_exists_add.mp h
  simp

lemma Euler.sub (e : Euler (G+H)) (g : Euler G) : Euler H := by
  intro v
  have h := e v
  rw [deg_add, Nat.even_add] at h
  exact h.mp (g v)

def sign (a b : Color) : ℤ := if a = b then -1 else 1

def weight (G : Edges V) (c : Paint V) (x : V) (k : Color) : ℤ :=
  (deg G x : ℤ) - 2 * (G.countP (fun e => x ∈ e ∧ c e = k) : ℤ)

abbrev Score (V : Type*) := V → Color → ℤ
def Valid (G : Edges V) (c : Paint V) (d : Score V) :=
  ∀ x y, s(x,y) ∈ G → ∀ k, 2 * sign (c s(x,y)) k ≤ d x k + d y k

def Solved (G : Edges V) := ∃ c : Paint V, Valid G c (weight G c)

@[simp] lemma weight_add (c : Paint V) (k : Color) :
    weight (G+H) c x k = weight G c x k + weight H c x k := by
  simp only [weight, deg_add, countP_add, Nat.cast_add]
  omega

lemma weight_congr {c d : Paint V} (h : ∀ e ∈ G, c e = d e) : weight G c = weight G d := by
  funext v i
  unfold weight
  rw [countP_eq_card_filter, countP_eq_card_filter]
  congr 4
  apply Multiset.filter_congr
  intro e he
  rw [h e he]

lemma paste (hg : Simple (G+H)) (c d : Paint V) :
    ∃ f : Paint V, weight (G+H) f = weight G c + weight H d ∧
      ∀ u, Valid G c u → Valid H d u → Valid (G+H) f u := by
  let f : Paint V := fun e => if e ∈ G then c e else d e
  have he : ∀ e ∈ G, f e = c e := fun e h => if_pos h
  have hd : ∀ e ∈ H, f e = d e := fun e h => if_neg (fun t => hg.sep t h)
  refine ⟨f, ?_, ?_⟩
  · funext v k
    rw [weight_add, weight_congr he, weight_congr hd]
    rfl
  · intro u a b x y h k
    rcases mem_add.mp h with p|p
    · rw [he _ p]; exact a x y p k
    · rw [hd _ p]; exact b x y p k

end Majority
