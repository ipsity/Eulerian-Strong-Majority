import Majority.Replace

/-! # Extremal decomposition / 极值分解
Maximise the number of edges in the closed trail based at the root.
The replacement cycle frees an incident edge, so a longer trail exists.
极大化含根闭迹的边数。替代环释放一条与闭迹相接的边，故可延长闭迹。 -/
namespace Majority
open Multiset
variable {V : Type*} [DecidableEq V] {a b x y r : V} {G D Q K : Edges V}

lemma path_reach (P : V → Prop) (step : ∀ x y, P x → s(x,y) ∈ G → P y)
    {l : List V} (sub : path a l b ≤ G) (ha : P a) : ∀ v ∈ a :: l, P v := by
  induction l generalizing a with
  | nil => simpa using ha
  | cons z l ih =>
    rw [path] at sub
    have hz := step a z ha (mem_of_le sub (mem_add.mpr (.inl (by simp))))
    intro v hv
    rcases List.mem_cons.mp hv with rfl|hv
    · exact ha
    exact ih ((Multiset.le_add_left _ _).trans sub) hz _ hv

lemma nonzero_vertex (h : G ≠ 0) : ∃ x, 0 < deg G x := by
  obtain ⟨e,he⟩ := exists_mem_of_ne_zero h
  induction e using Sym2.ind with
  | _ u v => exact ⟨u,deg_pos.mpr ⟨v,he⟩⟩

lemma root_contact (hs : Simple (K + D)) (t : Tour (K+D))
    (hr : 0 < deg (K+D) r) (dn : D ≠ 0) : ∃ v, Touch r K v ∧ 0 < deg D v := by
  by_contra! n
  have step : ∀ x y, Touch r K x → s(x,y) ∈ K+D → Touch r K y := by
    intro x y h he
    rcases mem_add.mp he with h'|h'
    · exact Or.inr (deg_pos.mpr ⟨_,back h'⟩)
    exact ((not_lt_of_ge (n x h)) (deg_pos.mpr ⟨_,h'⟩)).elim
  obtain ⟨v,hv⟩ := nonzero_vertex dn
  obtain ⟨l,eq⟩ := t.at_vertex hs hr
  have m : v ∈ r :: l := by
    have h : 0 < deg (K+D) v := by rw [deg_add]; omega
    rw [eq] at h
    exact (loop_mem (eq ▸ hs : Simple (path r l r))).mp h
  exact (not_lt_of_ge (n v (path_reach _ step eq.ge (.inl rfl) v m))) hv

def Spare (r : V) (G K : Edges V) :=
  Based r K ∧ ∃ Q D, G = K + (Q+D) ∧ Ring Q ∧ Inside (High G) Q

lemma spare_improve (s : Simple G) (e : Euler G)
    (mx : ∀ H, Spare r G H → H.card ≤ K.card)
    (bk : Based r K) (eg : G = K + (Q+D))
    (rq : Ring Q) (iq : Inside (High G) Q) (h : Touch r K x) (p : 0 < deg D x) : False := by
  subst G
  have ed := (e.sub (bk.even s.left)).sub (rq.1.even s.right.left)
  obtain ⟨H,bh,lt,le⟩ := bk.extend s.left ed s.right.right h p
  obtain ⟨t,eq⟩ := Multiset.le_iff_exists_add.mp le
  have g : K + (Q+D) = H + (Q+t) := by rw [add_comm Q D,← add_assoc,eq]; ac_rfl
  exact lt.not_ge (mx H ⟨bh,Q,t,g,rq,iq⟩)

lemma decomposition [Fintype V] (hs : Simple G) (t : Tour G)
    (cl : CliqueLow G) (nr : G.card % 3 ≠ 0) :
    ∃ Q W, G = Q + W ∧ Ring Q ∧ Tour W ∧ Inside (fun v => 0 < deg W v) Q := by
  obtain ⟨r,pr,root⟩ : ∃ r, 0 < deg G r ∧ ∀ v, deg G v = 2 → v = r ∨ s(r,v) ∈ G := by
    by_cases low : ∃ v, deg G v = 2
    · obtain ⟨r,hr⟩ := low
      refine ⟨r,by omega,?_⟩
      intro v hv; by_cases a : v = r
      · exact .inl a
      exact .inr (cl r v hr hv (Ne.symm a))
    · obtain ⟨v,hv⟩ := nonzero_vertex (G := G) (by rintro rfl; simp at nr)
      exact ⟨v,hv,fun x h => (low ⟨x,h⟩).elim⟩
  have init : Spare r G 0 := by
    obtain ⟨Q,l,h,u⟩ := high_ring hs t cl nr
    obtain ⟨d,eq⟩ := Multiset.le_iff_exists_add.mp l
    exact ⟨.inl rfl,Q,d,by rw [zero_add,← eq],h,u⟩
  obtain ⟨K,⟨bk,Q,D,eg,rq,iq⟩,mx⟩ := maximize (Spare r G) card G.card ⟨0,init⟩ (by
    rintro k ⟨_,q,d,eq,_,_⟩
    rw [eq,card_add]; omega)
  subst G
  have e := t.even hs
  have dis : ∀ v, 0 < deg D v → ¬Touch r K v := fun _ hv h =>
    spare_improve hs e mx bk rfl rq iq h hv
  have hi : Inside (High (Q+D)) D := by
    intro v hv
    have nt := dis v hv
    have zero : deg K v = 0 := Nat.eq_zero_of_not_pos (fun p => nt (.inr p))
    have pos : 0 < deg (K+(Q+D)) v := by simp only [deg_add]; omega
    rcases low_or_high e pos with low|high
    · rcases root v low with a|h
      · exact (nt (.inl a)).elim
      rcases mem_add.mp h with mk|h
      · exact (nt (.inr (deg_pos.mpr ⟨_,back mk⟩))).elim
      rcases mem_add.mp h with mq|md
      · have hh := iq v (deg_pos.mpr ⟨_,back mq⟩)
        unfold High at hh; omega
      exact (dis r (deg_pos.mpr ⟨_,md⟩) (.inl rfl)).elim
    · simpa [High,zero] using high
  obtain ⟨v,hv,p⟩ := root_contact hs t pr (by
    intro h; have hc := card_eq_zero.mpr h; rw [card_add] at hc; have := rq.2.1; omega)
  have pv : 0 < deg Q v := by
    rw [deg_add] at p
    have h : ¬ 0 < deg D v := fun d => dis _ d hv
    omega
  have dz : D = 0 := by
    by_contra nd
    have ed := (e.sub (bk.even hs.left)).sub (rq.1.even hs.right.left)
    obtain ⟨w,hw⟩ := deg_pos.mp pv
    obtain ⟨R,le,rr,avoid⟩ := replacement hs.right rq ed nd hi hw
    obtain ⟨F,eq⟩ := Multiset.le_iff_exists_add.mp le
    have f : s(v,w) ∈ F := (mem_add.mp (eq ▸ mem_add.mpr (.inl hw) :
      s(v,w) ∈ R+F)).resolve_left avoid
    have inside : Inside (High (K+(Q+D))) R := by
      intro u h
      have m := deg_le le u
      have pos := h.trans_le m
      rw [deg_add] at pos
      by_cases hq : 0 < deg Q u
      · exact iq u hq
      have hh := hi u (by omega)
      unfold High at *; rw [deg_add]; omega
    exact spare_improve hs e mx bk (congrArg (K + ·) eq) rr inside hv (deg_pos.mpr ⟨_,f⟩)
  subst D
  have visit : Inside (fun u => 0 < deg K u) Q := by
    intro u h
    have big := iq u h
    have lo := rq.2.2 u
    simp only [High,deg_add,deg_zero] at big
    omega
  refine ⟨Q,K,by rw [add_zero,add_comm],rq,?_,visit⟩
  rcases bk with rfl|⟨l,hl⟩
  · have := visit _ pv; simp at this
  exact ⟨r,l,hl⟩

end Majority
