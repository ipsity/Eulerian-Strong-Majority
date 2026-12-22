import Majority.High

/-! # The replacement cycle / 构造替代环 -/
namespace Majority
open Multiset
set_option linter.unusedSectionVars false
variable {V : Type*} [DecidableEq V] {x y z : V} {G D Q : Edges V}

lemma Ring.cut_at (hq : Ring Q) (hs : Simple Q) (xy : x ≠ y)
    (hx : 0 < deg Q x) (hy : 0 < deg Q y) :
    ∃ l r, Q = path x l y + path y r x := by
  obtain ⟨t,rfl⟩ := hq.1.at_vertex hs hx
  obtain ⟨l,r,eq⟩ := List.append_of_mem
    ((List.mem_cons.mp ((loop_mem hs).mp hy)).resolve_left xy.symm)
  exact ⟨l,r,by rw [eq,cut]⟩

lemma other_arc (hq : Ring Q) (hs : Simple Q) (xy : x ≠ y)
    (hx : 0 < deg Q x) (hy : 0 < deg Q y) (f : Sym2 V) :
    ∃ l r, Q = path x l y + path y r x ∧ f ∉ path x l y := by
  obtain ⟨l,r,eq⟩ := hq.cut_at hs xy hx hy
  by_cases h : f ∈ path x l y
  · refine ⟨r.reverse,l.reverse,by rw [rev,rev,add_comm,← eq],?_⟩
    rw [rev]
    exact fun t => (show Simple (path x l y + path y r x) from eq ▸ hs).sep h t
  exact ⟨l,r,eq,h⟩

lemma triangle_close (hs : Simple (Q+D)) (hq : Ring Q) (hx : 0 < deg Q x)
    (hy : 0 < deg Q y) (hxy : s(x,y) ∈ D) (hxz : s(x,z) ∈ D)
    (hyz : s(y,z) ∈ D) {f : Sym2 V} (hf : f ∈ Q) :
    ∃ Q', Q' ≤ Q+D ∧ Ring Q' ∧ f ∉ Q' := by
  have xy := hs.right.ne hxy
  obtain ⟨l,r,eq,nf⟩ := other_arc hq hs.left xy hx hy f
  have nd : (x :: (l ++ y :: r)).Nodup := by
    have he : path x (l ++ y :: r) x = Q := by rw [cut,← eq]
    have ss : Simple (path x (l ++ y :: r) x) := he.symm ▸ hs.left
    rw [List.nodup_iff_count_le_one]
    intro v
    have d := hq.2.2 v
    rw [← he,loop_deg ss] at d
    omega
  have sub : path x l y ≤ Q := eq.symm ▸ Multiset.le_add_right _ _
  have nd' : (x :: (l ++ [y])).Nodup := by
    have t : ((x :: (l ++ [y])) ++ r).Nodup := by simpa using nd
    exact t.of_append_left
  have close {w : List V} (nw : (x :: (l ++ y :: w)).Nodup)
      (len : 3 ≤ (l ++ y :: w).length) (inc : path y w x ⊆ D) :
      ∃ Q', Q' ≤ Q+D ∧ Ring Q' ∧ f ∉ Q' := by
    have inc' : path x (l ++ y :: w) x ⊆ Q+D := by
      rw [cut]
      intro e he
      exact mem_add.mpr ((mem_add.mp he).imp (mem_of_le sub) (fun h => inc h))
    obtain ⟨le,hr⟩ := make_ring hs nw len inc'
    refine ⟨_,le,hr,?_⟩
    rw [cut]
    exact fun h => (mem_add.mp h).elim nf (fun he => hs.sep hf (inc he))
  match l with
  | [] => exact (hs.sep (mem_of_le sub (by simp [path])) hxy).elim
  | [u] =>
    have uz : u ≠ z := by
      rintro rfl
      exact hs.sep (mem_of_le sub (show s(x,u) ∈ path x [u] y by simp [path])) hxz
    have xz := hs.right.ne hxz
    have yz := hs.right.ne hyz
    apply close (w := [z])
    · simp at nd' ⊢; tauto
    · simp
    · intro e he; simp only [path,mem_add,mem_edge] at he
      rcases he with rfl|rfl
      · exact hyz
      exact back hxz
  | _ :: _ :: _ =>
    apply close (w := []) nd'
    · simp
    · intro e he; rw [path,mem_edge] at he
      exact he.symm ▸ back hxy

lemma replacement [Fintype V] (hs : Simple (Q+D)) (hq : Ring Q)
    (ed : Euler D) (nd : D ≠ 0) (hi : Inside (High (Q+D)) D)
    {f : Sym2 V} (hf : f ∈ Q) : ∃ Q', Q' ≤ Q+D ∧ Ring Q' ∧ f ∉ Q' := by
  let A := fun v => 0 < deg D v
  by_cases n : NoRing D A
  · have nonempty : ∃ v, A v := by
      obtain ⟨e,h⟩ := exists_mem_of_ne_zero nd
      induction e using Sym2.ind with
      | _ u v => exact ⟨u,deg_pos.mpr ⟨v,h⟩⟩
    have many : Many D A := by
      intro v hv u
      by_contra! h
      have cap := bound (x := v) hs.right [u] (by
        intro w hw; exact List.mem_singleton.mpr (h w hw (deg_pos.mpr ⟨_,back hw⟩)))
      obtain ⟨k,hk⟩ := ed v
      unfold A at hv; simp at cap; omega
    obtain ⟨x,y,z,hx,hy,_,xy,xz,yz,cx,cy⟩ := ears hs.right n nonempty many
    have px : 0 < deg Q x := by
      have t := hi x hx
      have c := bound (x := x) hs.right [y,z] (by
        intro v h; simpa using cx v h (deg_pos.mpr ⟨_,back h⟩))
      unfold High at t; rw [deg_add] at t; simp at c; omega
    have py : 0 < deg Q y := by
      have t := hi y hy
      have c := bound (x := y) hs.right [x,z] (by
        intro v h; simpa using cy v h (deg_pos.mpr ⟨_,back h⟩))
      unfold High at t; rw [deg_add] at t; simp at c; omega
    exact triangle_close hs hq px py xy xz yz hf
  · unfold NoRing at n
    push_neg at n
    obtain ⟨R,le,r,_⟩ := n
    exact ⟨R,le.trans (Multiset.le_add_left _ _),r,fun h => hs.sep hf (mem_of_le le h)⟩

end Majority
