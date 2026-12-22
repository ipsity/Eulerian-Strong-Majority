import Majority.Table

/-! # The one-circuit cases / 单回路情形
Only the selected degree-two vertices may have a monochromatic visit.
Only they can contribute a negative balance, and they are nonadjacent.
仅被选中的二度点可能有负的颜色余量，且它们互不相邻。 -/
namespace Majority
open Multiset
variable {V : Type*} [DecidableEq V] {a b : V} {G : Edges V}
    {l r : List V} {x y : Color}

lemma mul_three (hs : Simple G) (t : Tour G) (h : G.card%3 = 0) : Solved G := by
  obtain ⟨a,l,rfl⟩ := t
  rw [size_path] at h
  let B := fee a 0 + fee a 2
  have g : guardAt B a 2 0 ∧ guardAt B a 0 2 := by
    constructor <;> intro k <;> fin_cases k <;> simp [B,fee,sign]
  have pr : Layout (rem3 l) 2 0 0 1 2 2 := by unfold rem3; rw [h]; decide
  have m : ∀ v ∈ l, ∀ k, 0 ≤ B v k := fun v _ k => twin a (by decide : (0 : Color) ≠ 2) v k
  exact (segment hs pr g.1 g.2 m (fun _ => ⟨by decide,
    twin a (by decide : (0 : Color) ≠ 2) a⟩)).finish le_rfl

lemma one_low (hs : Simple G) (t : Tour G) (h : G.card%3 = 1)
    (ha : deg G a = 2) : Solved G := by
  obtain ⟨l,rfl⟩ := t.at_vertex hs (x := a) (by omega)
  rw [size_path] at h
  rw [loop_deg hs,List.count_cons_self] at ha
  let B := fee a 0 + fee a 0
  have g : guardAt B a 0 0 := by
    intro k
    simp [B,fee,sign]
    split <;> decide
  have pr : Layout (rem3 l) 0 0 0 1 2 0 := by unfold rem3; rw [h]; decide
  have mid : ∀ v ∈ l, ∀ k, 0 ≤ B v k := by
    intro v hv k
    have ne : v ≠ a := by
      rintro rfl
      have := List.count_pos_iff.mpr hv
      omega
    simp [B,fee,ne]
  exact (segment hs pr g g mid (by
    rintro rfl; exact (hs.ne (x := a) (y := a) (by simp [path]) rfl).elim)).finish le_rfl

lemma doubled (ne : a ≠ b) (x y : Color) :
    guardAt (fee a x + fee b y + (fee a x + fee b y)) a x x := by
  intro k
  simp [fee, sign, ne]
  split <;> decide

lemma low_arc (hs : Simple (path a l b + path a r b))
    (da : deg (path a l b + path a r b) a = 2)
    (db : deg (path a l b + path a r b) b = 2)
    (ne : a ≠ b) (nl : l ≠ []) (pr : ∃ p q, Layout (rem3 l) x y x p q y) :
    Tile (path a l b) (fee a x + fee b y) (fee a x + fee b y + (fee a x + fee b y)) := by
  obtain ⟨p,q,pr⟩ := pr
  have gb := doubled ne.symm y x
  rw [add_comm (fee b y)] at gb
  refine segment hs.left pr (doubled ne x y) gb ?_ (fun h => (nl h).elim)
  intro v hv k
  rw [deg_add,path_degree hs.left,path_degree hs.right] at da db
  simp [ne,ne.symm] at da db
  have pos := List.count_pos_iff.mpr hv
  have va : v ≠ a := by rintro rfl; omega
  have vb : v ≠ b := by rintro rfl; omega
  simp [fee,va,vb]

lemma two_low_colour (hs : Simple G) (t : Tour G) (h : G.card%3 = 2)
    (ha : deg G a = 2) (hb : deg G b = 2) (ne : a ≠ b) (na : s(a,b) ∉ G) : Solved G := by
  obtain ⟨l,r,eq⟩ := t.cut_pair hs ne (by omega) (by omega)
  have gen : ∀ l r, G = path a l b + path a r b → Solved G := by
    intro m n he
    have nm : m ≠ [] := by rintro rfl; rw [he] at na; simp [path] at na
    have nn : n ≠ [] := by rintro rfl; rw [he] at na; simp [path] at na
    rw [he] at hs ha hb h ⊢
    have cert : ∃ y : Color, (∃ p q, Layout (rem3 m) 0 y 0 p q y) ∧
        (∃ p q, Layout (rem3 n) 0 y 0 p q y) := by
      rw [card_add,size_path,size_path,Nat.add_mod] at h
      change (rem3 m + rem3 n)%3 = 2 at h
      have mm : rem3 m < 3 := Nat.mod_lt _ (by decide)
      have mn : rem3 n < 3 := Nat.mod_lt _ (by decide)
      have cases := show ∀ i j : Fin 3, (i.val+j.val)%3 = 2 →
          ∃ y : Color, (∃ p q, Layout i 0 y 0 p q y) ∧
            (∃ p q, Layout j 0 y 0 p q y) by decide
      exact cases ⟨_,mm⟩ ⟨_,mn⟩ h
    obtain ⟨y,h₁,h₂⟩ := cert
    have p := low_arc hs ha hb ne nm h₁
    rw [add_comm] at hs ha hb
    have q := low_arc hs ha hb ne nn h₂
    exact (Tile.join (by rwa [add_comm]) p q).finish le_rfl
  exact gen l r.reverse (by rw [rev,← eq])

theorem tour_colouring [Fintype V] (hs : Simple G) (t : Tour G) : Solved G := by
  by_cases m : G.card%3 = 0
  · exact mul_three hs t m
  by_cases m1 : G.card%3 = 1 ∧ ∃ v, deg G v = 2
  · obtain ⟨h,x,hx⟩ := m1
    exact one_low hs t h hx
  by_cases cl : CliqueLow G
  · obtain ⟨Q,W,rfl,r,w,share⟩ := decomposition hs t cl m
    rcases seven_cuts hs.left hs.right r w share m with f|f
    · exact solveFour hs f
    exact solveSix hs f
  unfold CliqueLow at cl
  push_neg at cl
  obtain ⟨x,y,hx,hy,ne,na⟩ := cl
  have h1 : G.card%3 ≠ 1 := fun e => m1 ⟨e,x,hx⟩
  exact two_low_colour hs t (by omega) hx hy ne na

end Majority
