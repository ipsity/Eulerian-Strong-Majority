import Majority.Basic

/-! # Closed trails and splicing / 闭迹与拼接
The list records internal vertices. Repeated vertices are permitted.
列表记录内部顶点，允许多次经过同一顶点。 -/
namespace Majority
open Multiset
set_option linter.unusedSectionVars false
variable {V : Type*} [DecidableEq V] {a b x y z : V} {G H K : Edges V} {l : List V}

def path (a : V) : List V → V → Edges V
  | [], b => edge a b
  | z :: l, b => edge a z + path z l b

lemma cut (a : V) (l : List V) (x : V) (r : List V) (b : V) :
    path a (l ++ x :: r) b = path a l x + path x r b := by
  induction l generalizing a with
  | nil => rfl
  | cons z l ih => simp only [List.cons_append, path, ih, add_assoc]

lemma rev (a : V) (l : List V) (b : V) : path a l.reverse b = path b l a := by
  induction l generalizing a b with
  | nil => exact edge_comm a b
  | cons z l ih =>
    rw [List.reverse_cons, cut, ih, path, path, edge_comm z b, add_comm]

@[simp] lemma size_path (a b : V) (l : List V) :
    (path a l b).card = l.length + 1 := by
  induction l generalizing a <;> simp [path, *, Nat.add_comm]

lemma path_degree (hs : Simple (path a l b)) (v : V) :
    deg (path a l b) v =
      2 * l.count v + (if v = a then 1 else 0) + (if v = b then 1 else 0) := by
  induction l generalizing a with
  | nil =>
    have ne : a ≠ b := hs.ne (by simp [path])
    simp only [path, deg_edge, List.count_nil]
    split_ifs <;> grind
  | cons z l ih =>
    rw [path] at hs ⊢
    have ne : a ≠ z := hs.left.ne (by simp)
    simp only [deg_add, deg_edge, ih hs.right, List.count_cons, beq_iff_eq]
    split_ifs <;> grind

lemma loop_deg (hs : Simple (path a l a)) (x : V) :
    deg (path a l a) x = 2 * (a :: l).count x := by
  simp only [path_degree hs, List.count_cons, beq_iff_eq]
  split_ifs <;> grind

lemma loop_mem (hs : Simple (path a l a)) :
    0 < deg (path a l a) x ↔ x ∈ a :: l := by
  rw [loop_deg hs, ← List.count_pos_iff]
  omega

def Tour (G : Edges V) := ∃ a l, G = path a l a
def Based (a : V) (G : Edges V) := G = 0 ∨ ∃ l, G = path a l a
def Touch (a : V) (G : Edges V) (x : V) := x = a ∨ 0 < deg G x

lemma Tour.even (t : Tour G) (hs : Simple G) : Euler G := by
  obtain ⟨a,l,rfl⟩ := t
  intro x
  rw [loop_deg hs]
  exact ⟨_,two_mul _⟩

lemma Tour.at_vertex (t : Tour G) (hs : Simple G) (h : 0 < deg G x) :
    ∃ l, G = path x l x := by
  obtain ⟨a,l,rfl⟩ := t
  rcases List.mem_cons.mp ((loop_mem hs).mp h) with rfl|hl
  · exact ⟨l,rfl⟩
  obtain ⟨l,r,rfl⟩ := List.append_of_mem hl
  exact ⟨r ++ a :: l, by rw [cut,cut,add_comm]⟩

lemma Based.even (t : Based a G) (hs : Simple G) : Euler G := by
  rcases t with rfl|⟨l,rfl⟩
  · intro x; simp
  · exact Tour.even ⟨a,l,rfl⟩ hs

lemma Based.join (t : Based a G) (hs : Simple G) (h : Touch a G x)
    (l : List V) : Based a (G + path x l x) := by
  rcases h with rfl|h
  · rcases t with rfl|⟨r,rfl⟩
    · exact .inr ⟨l, by rw [zero_add]⟩
    exact .inr ⟨r ++ x :: l, by rw [cut]⟩
  · rcases t with rfl|⟨r,rfl⟩
    · simp at h
    have rx := Tour.at_vertex ⟨a,r,rfl⟩ hs h
    obtain ⟨m,hm⟩ := rx
    have ha : a ∈ x :: m := by
      apply (loop_mem (hm ▸ hs : Simple (path x m x))).mp
      rw [← hm, loop_mem hs]; simp
    rw [hm]
    rcases List.mem_cons.mp ha with rfl | ha
    · exact .inr ⟨m ++ a :: l, by rw [cut]⟩
    obtain ⟨p,q,rfl⟩ := List.append_of_mem ha
    exact .inr ⟨q ++ x :: (l ++ x :: p), by rw [cut, cut, cut]; ac_rfl⟩

lemma maximize {α : Type*} (P : α → Prop) (size : α → ℕ) (n : ℕ)
    (h : ∃ a, P a) (b : ∀ a, P a → size a ≤ n) :
    ∃ a, P a ∧ ∀ c, P c → size c ≤ size a := by
  classical
  let q (i : ℕ) := ∃ a, P a ∧ size a = i
  obtain ⟨a,ha⟩ := h
  obtain ⟨c,hc,eq⟩ := Nat.findGreatest_spec (P := q) (b a ha) ⟨a,ha,rfl⟩
  exact ⟨c,hc,fun d hd => eq.symm ▸ (Nat.le_findGreatest (P := q) (b d hd) ⟨d,hd,rfl⟩)⟩

/-- A longest nonempty trail starting at a nonisolated vertex must close.
从非孤立点出发的最长迹必闭合。 -/
lemma loop_through (hs : Simple G) (e : Euler G) (h : 0 < deg G x) :
    ∃ l, path x l x ≤ G := by
  obtain ⟨y,hy⟩ := deg_pos.mp h
  let P (H : Edges V) := H ≤ G ∧ ∃ l b, H = path x l b
  obtain ⟨_,⟨le, l, b, rfl⟩, mx⟩ := maximize P card G.card
    ⟨edge x y, edge_le.mpr hy, [], y, rfl⟩ (fun _ a => card_le_card a.1)
  by_cases eb : b = x
  · exact ⟨l, eb ▸ le⟩
  obtain ⟨D,eq⟩ := Multiset.le_iff_exists_add.mp le
  have ev := e b
  rw [eq, deg_add, path_degree (hs.sub le), if_neg eb, if_pos rfl] at ev
  obtain ⟨n,hn⟩ := ev
  obtain ⟨v,hv⟩ := deg_pos.mp (show 0 < deg D b by omega)
  have t := mx (path x (l ++ [b]) v) ⟨by
    rw [cut,eq]; exact Multiset.add_le_add_left (edge_le.mpr hv),_,_,rfl⟩
  simp at t

lemma Based.extend (t : Based a K) (hK : Simple K) (e : Euler G)
    (sG : Simple G) (h : Touch a K x) (p : 0 < deg G x) :
    ∃ H, Based a H ∧ K.card < H.card ∧ H ≤ K + G := by
  obtain ⟨l,hl⟩ := loop_through sG e p
  exact ⟨_,t.join hK h l, by simp, Multiset.add_le_add_left hl⟩

end Majority
