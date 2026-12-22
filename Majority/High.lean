import Majority.Rings

/-! # Removing vertices of degree two / 删去二度点后的长环 -/
namespace Majority
open Multiset
variable {V : Type*} [DecidableEq V] {x y z : V} {G : Edges V}

def CliqueLow (G : Edges V) := ∀ a b, deg G a = 2 → deg G b = 2 → a ≠ b → s(a,b) ∈ G
def High (G : Edges V) (v : V) := 4 ≤ deg G v

lemma low_or_high (e : Euler G) (h : 0 < deg G x) : deg G x = 2 ∨ High G x := by
  obtain ⟨k,hk⟩ := e x
  unfold High
  omega

omit [DecidableEq V] in
lemma back {a b : V} (h : s(a,b) ∈ G) : s(b,a) ∈ G := by rwa [Sym2.eq_swap]

lemma high_exists (hs : Simple G) (t : Tour G) (cl : CliqueLow G) (r : G.card % 3 ≠ 0) :
    ∃ x, High G x := by
  by_contra! hn
  obtain ⟨a,l,rfl⟩ := t
  have nd : (a :: l).Nodup := by
    rw [List.nodup_iff_count_le_one]
    intro v
    specialize hn v; unfold High at hn; rw [loop_deg hs] at hn
    omega
  have low (v) (m : v ∈ a :: l) :=
    (low_or_high (Tour.even ⟨a,l,rfl⟩ hs) ((loop_mem hs).mpr m)).resolve_right (hn v)
  cases l with
  | nil => exact (hs.ne (x := a) (y := a) (by simp [path])) rfl
  | cons b l =>
    cases l with
    | nil =>
      rw [path,path,edge_comm b a] at hs
      exact hs.sep (e := s(a,b)) (by simp) (by simp)
    | cons c l =>
      cases l with
      | nil => simp at r
      | cons d l =>
        have ha := low a (by simp)
        have hb := low b (by simp)
        have hc := low c (by simp)
        have hd := low d (by simp)
        simp only [List.nodup_cons,List.mem_cons,not_or] at nd
        have h := two_limit hs ha (cl _ _ ha hb nd.1.1) (cl _ _ ha hc nd.1.2.1)
          nd.2.1.1 (cl _ _ ha hd nd.1.2.2.1)
        grind

lemma two_low (hs : Simple G) (cl : CliqueLow G) (hx : High G x)
    (p : s(x,y) ∈ G) (ly : deg G y = 2)
    (q : s(x,z) ∈ G) (lz : deg G z = 2) (ne : y ≠ z) :
    ∀ w, deg G w = 2 → w = y ∨ w = z := by
  intro w hw
  by_cases h : w = y
  · exact Or.inl h
  have t := two_limit hs ly (back p) (cl _ _ ly lz ne) (hs.ne q) (cl _ _ ly hw (Ne.symm h))
  unfold High at hx
  rcases t with rfl|t
  · omega
  exact Or.inr t

lemma outside (hs : Simple G) (hx : High G x) (u v : V) :
    ∃ w, s(x,w) ∈ G ∧ w ≠ u ∧ w ≠ v := by
  by_contra! h
  have m := bound (x := x) hs [u,v] (by
    intro w p; simp; by_cases hw : w = u
    · exact .inl hw
    exact .inr (h _ p hw))
  unfold High at hx
  simp at m
  omega

lemma low_pair (hs : Simple G) (e : Euler G) (hx : High G x)
    (cap : ∀ w, s(x,w) ∈ G → High G w → w = y ∨ w = z) :
    ∃ a b, s(x,a) ∈ G ∧ s(x,b) ∈ G ∧ deg G a = 2 ∧ deg G b = 2 ∧ a ≠ b := by
  obtain ⟨a,p,ay,az⟩ := outside hs hx y z
  have ha := (low_or_high e (deg_pos.mpr ⟨x,back p⟩)).resolve_right
    (fun h => (cap _ p h).elim ay az)
  have ex : ∃ b, s(x,b) ∈ G ∧ b ∉ [y,z,a] := by
    by_contra! hn
    have m := bound hs [y,z,a] hn
    unfold High at hx; simp at m; omega
  obtain ⟨b,q,h⟩ := ex
  simp at h
  have hb := (low_or_high e (deg_pos.mpr ⟨x,back q⟩)).resolve_right
    (fun t => (cap _ q t).elim h.1 h.2.1)
  exact ⟨a,b,p,q,ha,hb,Ne.symm h.2.2⟩

lemma high_ring [Fintype V] (hs : Simple G) (t : Tour G) (cl : CliqueLow G)
    (r : G.card % 3 ≠ 0) : ∃ Q, Q ≤ G ∧ Ring Q ∧ Inside (High G) Q := by
  have e := t.even hs
  have many : Many G (High G) := by
    intro x hx y
    by_contra! hn
    have cap : ∀ v, s(x,v) ∈ G → High G v → v = y ∨ v = y :=
      fun v h d => .inl (hn v h d)
    obtain ⟨a,b,p,q,ha,hb,ne⟩ := low_pair hs e hx cap
    have lim := two_low hs cl hx p ha q hb ne
    have bnd := bound (x := x) hs [y,a,b] (by
      intro v h
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      rcases low_or_high e (deg_pos.mpr ⟨x,back h⟩) with h'|h'
      · exact .inr (lim v h')
      exact .inl (hn v h h'))
    simp at bnd; unfold High at hx; omega
  by_contra h
  have no : NoRing G (High G) := fun Q le hr hi => h ⟨Q,le,hr,hi⟩
  obtain ⟨x,y,z,hx,hy,_,xy,_,_,cx,cy⟩ := ears hs no (high_exists hs t cl r) many
  obtain ⟨a,b,p,q,ha,hb,ne⟩ := low_pair hs e hx cx
  obtain ⟨c,_,pc,_,hc,_,_⟩ := low_pair hs e hy cy
  have ab := cl a b ha hb ne
  have lx := hs.ne xy
  have hcy : c = a ∨ c = b := two_low hs cl hx p ha q hb ne c hc
  unfold High at hy
  rcases hcy with rfl|rfl
  · rcases two_limit hs ha (back p) ab (hs.ne q) (back pc) with h|h
    · exact lx h.symm
    · subst y; omega
  · rcases two_limit hs hb (back q) (back ab) (hs.ne p) (back pc) with h|h
    · exact lx h.symm
    · subst y; omega

end Majority
