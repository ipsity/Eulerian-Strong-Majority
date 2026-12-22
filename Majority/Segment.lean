import Majority.Cuts

/-! # Periodic extension with endpoint contributions / 三周期延拓与端点贡献
A colour contributes -1 to its own count balance and +1 to the other two.
For each segment, reserve the two endpoint contributions and prove that the
remaining internal contribution is nonnegative. The common budget B is exactly
the sum of all the reserved contributions when we finish assembling a graph.
每段先扣去两端的贡献。内部的异色对使剩余量非负。最后将各段预留值之和取为 B。 -/
namespace Majority
open Multiset
set_option linter.unusedSectionVars false
variable {V : Type*} [DecidableEq V] {a b u : V} {G H : Edges V} {l : List V}
  {s t x y z last : Color} {B M N : Score V}

def fee (a : V) (x : Color) : Score V :=
  fun v k => if v = a then sign x k else 0

def guardAt (B : Score V) (a : V) (s x : Color) :=
  ∀ k, (if x = k then (-2 : ℤ) else if s = k then 0 else 2) ≤ B a k

def Tile (G : Edges V) (M B : Score V) : Prop :=
  ∃ c, M ≤ weight G c ∧ Valid G c (weight G c - M + B)

lemma Valid.mono {c : Paint V} (h : Valid G c M) (le : M ≤ N) : Valid G c N := by
  intro u v e k
  exact (h u v e k).trans (add_le_add (le u k) (le v k))

lemma Tile.join (hs : Simple (G+H)) (g : Tile G M B) (h : Tile H N B) :
    Tile (G+H) (M+N) B := by
  obtain ⟨c,gc,vc⟩ := g
  obtain ⟨d,gd,vd⟩ := h
  obtain ⟨f,eq,vf⟩ := paste hs c d
  refine ⟨f,?_,?_⟩
  · rw [eq]; exact fun v k => add_le_add (gc v k) (gd v k)
  rw [eq]
  apply vf
  · apply vc.mono
    intro u k
    simp only [Pi.add_apply,Pi.sub_apply]
    have ht : N u k ≤ weight H d u k := gd u k
    omega
  · apply vd.mono
    intro u k
    simp only [Pi.add_apply,Pi.sub_apply]
    have ht : M u k ≤ weight G c u k := gc u k
    omega

lemma Tile.finish (h : Tile G M B) (le : B ≤ M) : Solved G := by
  obtain ⟨c,_,v⟩ := h
  refine ⟨c,v.mono ?_⟩
  intro a k
  simp only [Pi.add_apply,Pi.sub_apply]
  have ht : B a k ≤ M a k := le a k
  omega

lemma single_weight (h : a ≠ b) (x : Color) :
    weight (edge a b) (fun _ => x) = fee a x + fee b x := by
  funext v i
  rw [weight,deg_edge]
  simp only [edge,countP_eq_card_filter,filter_singleton,
    Sym2.mem_iff,Pi.add_apply,fee,sign]
  split_ifs <;> simp_all

lemma single_valid {k : Color} {v : V} (h : 2 * sign x k ≤ M a k + M b k)
    (e : s(u,v) ∈ edge a b) :
    2 * sign x k ≤ M u k + M v k := by
  rcases Sym2.eq_iff.mp (mem_edge.mp e) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h
  rwa [add_comm (M u k)]

lemma twin (a : V) (h : x ≠ y) (v : V) (k : Color) :
    0 ≤ fee a x v k + fee a y v k := by
  simp only [fee,sign]
  split_ifs <;> grind

/-- For length residue r, the terminal colour is last and the penultimate
colour avoids t. The second colour y avoids s. -/
def Layout (r : ℕ) (s t x y z last : Color) : Prop :=
  x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ s ≠ y ∧
  ((r = 0 ∧ last = z ∧ t ≠ y) ∨ (r = 1 ∧ last = x ∧ t ≠ z) ∨
    (r = 2 ∧ last = y ∧ t ≠ x))

instance (r : ℕ) (s t x y z last : Color) : Decidable (Layout r s t x y z last) := by
  unfold Layout; infer_instance

lemma Layout.tail (h : Layout (rem3 (u::l)) s t x y z last) :
    Layout (rem3 l) x t y z x last := by
  have hr : rem3 (u::l) = (rem3 l + 1)%3 := by
    unfold rem3
    rw [Nat.mod_add_mod]
    rfl
  rw [hr] at h
  have bound : rem3 l < 3 := Nat.mod_lt _ (by decide)
  obtain ⟨xy,yz,zx,_,h⟩ := h
  refine ⟨yz,zx,xy,zx.symm,?_⟩
  rcases h with ⟨h,rfl,ne⟩|⟨h,rfl,ne⟩|⟨h,rfl,ne⟩
  · exact .inr (.inr ⟨by omega,rfl,ne⟩)
  · exact .inl ⟨by omega,rfl,ne⟩
  exact .inr (.inl ⟨by omega,rfl,ne⟩)

lemma segment (hs : Simple (path a l b)) (h : Layout (rem3 l) s t x y z last)
    (ga : guardAt B a s x) (gb : guardAt B b t last)
    (mid : ∀ v ∈ l, ∀ k, 0 ≤ B v k)
    (short : l = [] → s ≠ t ∧ ∀ k, 0 ≤ B a k) :
    Tile (path a l b) (fee a x + fee b last) B := by
  induction l generalizing a s x y z B with
  | nil =>
    have hx : last = x := (show last = x ∧ t ≠ z by simpa [rem3] using h.2.2.2.2).1
    subst last
    rw [path] at hs ⊢
    have ne := hs.ne (x := a) (y := b) (by simp)
    refine ⟨fun _ => x, (single_weight ne x).ge, ?_⟩
    rw [single_weight ne x,sub_self,zero_add]
    intro u v e k
    apply single_valid _ e
    obtain ⟨st,nn⟩ := short rfl
    have ba := ga k
    have bb := gb k
    specialize nn k
    unfold sign
    split_ifs at * <;> grind
  | cons u l ih =>
    rw [path] at hs ⊢
    have au : a ≠ u := hs.left.ne (by simp)
    let D := fee u x + fee u y + B
    have add (v : V) (k : Color) : D v k = fee u x v k + fee u y v k + B v k := rfl
    have up (v : V) (k : Color) : B v k ≤ D v k := by
      rw [add]; have := twin u h.1 v k; omega
    have zu (k : Color) := mid u (by simp) k
    have gu : guardAt D u x y := by
      intro k
      rw [add]; simp only [fee,sign]
      have := zu k
      have xy := h.1
      split_ifs <;> grind
    have gt : guardAt D b t last := fun k => (gb k).trans (up _ _)
    have m : ∀ v ∈ l, ∀ k, 0 ≤ D v k :=
      fun v hv k => (mid v (List.mem_cons_of_mem _ hv) k).trans (up _ _)
    have sc : l = [] → x ≠ t ∧ ∀ k, 0 ≤ D u k := by
      rintro rfl
      have hh : t ≠ x := by
        exact (show last = y ∧ t ≠ x by simpa [rem3] using h.2.2.2.2).2
      exact ⟨hh.symm,fun k => (zu k).trans (up _ _)⟩
    obtain ⟨c,le,vc⟩ := ih hs.right h.tail gu gt m sc
    obtain ⟨f,hf,vf⟩ := paste hs (fun _ => x) c
    rw [single_weight au] at hf
    refine ⟨f,?_,?_⟩
    · rw [hf]
      intro v k
      have hl := le v k
      have := twin u h.1 v k
      simp only [Pi.add_apply] at hl ⊢
      omega
    rw [hf]
    apply vf
    · refine Valid.mono (M := D) ?_ ?_
      · intro v w e k
        apply single_valid _ e
        apply le_trans (b := B a k + D u k) _ (add_le_add (up a k) le_rfl)
        have ag := ga k
        have un := zu k
        have xy := h.1
        have sy := h.2.2.2.1
        rw [add]
        simp only [fee,sign]
        split_ifs at * <;> grind
      · intro v k
        have hl := le v k
        simp only [D,Pi.add_apply,Pi.sub_apply] at hl ⊢
        omega
    · apply vc.mono
      intro v k
      simp only [D,Pi.add_apply,Pi.sub_apply]
      omega

end Majority
