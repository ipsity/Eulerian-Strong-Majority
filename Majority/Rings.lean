import Majority.Walk

/-! # Long cycles or a pair of degree-two neighbours / 长环或相邻的二度点 -/
namespace Majority
open Multiset
set_option linter.unusedSectionVars false
variable {V : Type*} [DecidableEq V] {a b x y z : V} {G H K Q : Edges V} {l : List V}

lemma bound (sG : Simple G) (S : List V) (h : ∀ y, s(x,y) ∈ G → y ∈ S) :
    deg G x ≤ S.length := by
  rw [deg,countP_eq_card_filter, ← Multiset.coe_card (S.map (fun y => s(x,y))) |>.trans
    (List.length_map (f := fun y => s(x,y)))]
  apply card_le_card
  apply (Multiset.le_iff_subset (sG.nd.filter _)).mpr
  intro e he
  obtain ⟨hm,hx⟩ := mem_filter.mp he
  obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp hx
  exact Multiset.mem_coe.mpr (List.mem_map.mpr ⟨y,h y hm,rfl⟩)

lemma two_limit (_hs : Simple G) (d : deg G x = 2)
    (ha : s(x,a) ∈ G) (hb : s(x,b) ∈ G) (ne : a ≠ b)
    (hy : s(x,y) ∈ G) : y = a ∨ y = b := by
  let S := edge x a + edge x b
  have nd : S.Nodup := by
    unfold S; rw [nodup_add]
    refine ⟨nodup_singleton _, nodup_singleton _, Multiset.disjoint_left.mpr ?_⟩
    intro e he h'
    have eq := Sym2.eq_iff.mp ((mem_edge.mp he).symm.trans (mem_edge.mp h'))
    grind
  have h : S ≤ G := by
    apply (Multiset.le_iff_subset nd).mpr
    intro e m
    simp only [S,mem_add,mem_edge] at m
    rcases m with rfl|rfl <;> assumption
  obtain ⟨D,eq⟩ := Multiset.le_iff_exists_add.mp h
  rw [eq] at hy d
  simp only [S,deg_add,deg_edge, true_or, if_true] at d
  rcases mem_add.mp hy with hy|hy
  · simp only [S,mem_add,mem_edge,Sym2.eq_iff] at hy
    grind
  · have := deg_pos.mpr ⟨y,hy⟩
    omega

lemma path_support (h : s(x,y) ∈ path a l b) : x = a ∨ x ∈ l ∨ x = b := by
  induction l generalizing a with
  | nil => simp [path] at h; simp; tauto
  | cons z l ih =>
    rw [path,mem_add] at h
    rcases h with h|h
    · simp only [mem_edge,Sym2.eq_iff] at h; simp; tauto
    · have := ih h; simp; tauto

lemma path_internal (h : s(x,y) ∈ path a (z :: l) b) :
    x ∈ z :: l ∨ y ∈ z :: l := by
  induction l generalizing z a with
  | nil => simp [path] at h; simp; grind
  | cons w l ih =>
    rw [path,mem_add] at h
    rcases h with h|h
    · simp only [mem_edge,Sym2.eq_iff] at h; simp; tauto
    · have := ih h; simp only [List.mem_cons] at *; tauto

lemma path_nd (nd : (a :: l).Nodup) (nb : b ∉ l)
    (h : a = b → 2 ≤ l.length) : (path a l b).Nodup := by
  induction l generalizing a with
  | nil => exact nodup_singleton _
  | cons z l ih =>
    have nz : z ≠ b := fun e => nb (e ▸ List.mem_cons_self)
    have ha := (List.nodup_cons.mp nd).1
    have hz := (List.nodup_cons.mp nd).2
    have hit := ih hz (fun e => nb (List.mem_cons_of_mem _ e)) (fun e => (nz e).elim)
    rw [path, nodup_add]
    refine ⟨nodup_singleton _,hit,Multiset.disjoint_left.mpr ?_⟩
    intro e he hm
    rw [mem_edge] at he
    subst e
    cases l with
    | nil => simp [path] at hm; simp at h ha; grind
    | cons w t =>
      have := path_internal hm
      simp only [List.nodup_cons,List.mem_cons] at hz ha this
      tauto

def Ring (Q : Edges V) := Tour Q ∧ 4 ≤ Q.card ∧ ∀ v, deg Q v ≤ 2
def Inside (A : V → Prop) (Q : Edges V) := ∀ v, 0 < deg Q v → A v

lemma make_ring (hs : Simple G) (nd : (a :: l).Nodup) (len : 3 ≤ l.length)
    (h : path a l a ⊆ G) :
    path a l a ≤ G ∧ Ring (path a l a) := by
  have le := (Multiset.le_iff_subset
    (path_nd nd (List.nodup_cons.mp nd).1 (fun _ => by omega))).mpr h
  refine ⟨le,⟨a,l,rfl⟩,by rw [size_path]; omega,?_⟩
  intro v
  rw [loop_deg (hs.sub le)]
  have := List.nodup_iff_count_le_one.mp nd v
  omega

def line (a : V) : List V → Edges V
  | [] => 0
  | v :: t => edge a v + line v t

lemma line_cut (a : V) (l : List V) (x : V) (r : List V) :
    line a (l ++ x :: r) = path a l x + line x r := by
  induction l generalizing a with
  | nil => rfl
  | cons z l ih => simp only [List.cons_append, line, path, ih, add_assoc]

def Along (G : Edges V) (A : V → Prop) (l : List V) :=
  l.Nodup ∧ (∀ v ∈ l, A v) ∧ ∀ x t, l = x :: t → line x t ⊆ G

lemma Along.prepend {A : V → Prop} (p : Along G A (x :: l)) (e : s(x,y) ∈ G)
    (ay : A y) (ny : y ∉ x :: l) : Along G A (y :: x :: l) := by
  refine ⟨List.nodup_cons.mpr ⟨ny,p.1⟩, ?_, ?_⟩
  · intro v h; rcases List.mem_cons.mp h with rfl|h
    · exact ay
    exact p.2.1 _ h
  · intro u w hEq
    cases hEq
    intro v h
    rw [line,mem_add,mem_edge] at h
    rcases h with rfl|h
    · rwa [Sym2.eq_swap]
    exact p.2.2 _ _ rfl h

def NoRing (G : Edges V) (A : V → Prop) :=
  ∀ Q, Q ≤ G → Ring Q → Inside A Q → False

lemma tips {A : V → Prop} (hs : Simple G) (no : NoRing G A)
    (p : Along G A (x :: y :: z :: l)) (mx : ∀ t, Along G A t → t.length ≤ l.length + 3) :
    ∀ v, s(x,v) ∈ G → A v → v = y ∨ v = z := by
  intro v hv av
  by_cases hm : v ∈ x :: y :: z :: l
  · simp only [List.mem_cons] at hm
    rcases hm with h|h|h|h
    · exact ((hs.ne hv) h.symm).elim
    · exact Or.inl h
    · exact Or.inr h
    obtain ⟨u,w,rfl⟩ := List.append_of_mem h
    let t := y :: z :: (u ++ [v])
    have eq : x :: y :: z :: (u ++ v :: w) = (x :: t) ++ w := by simp [t]
    have nd : (x :: t).Nodup := (eq ▸ p.1 : ((x :: t) ++ w).Nodup).of_append_left
    have he : path x t x ⊆ G := by
      have hsub := p.2.2 _ _ rfl
      rw [show y :: z :: (u ++ v :: w) = (y :: z :: u) ++ v :: w from rfl, line_cut] at hsub
      change path x ((y :: z :: u) ++ [v]) x ⊆ G
      rw [cut, path]
      intro e he
      rcases mem_add.mp he with he|he
      · exact hsub (mem_add.mpr (.inl he))
      · rw [mem_edge] at he; subst e; rwa [Sym2.eq_swap]
    obtain ⟨le,r⟩ := make_ring hs nd (by simp [t]) he
    refine (no _ le r ?_).elim
    intro b hb
    apply p.2.1
    rw [eq]
    exact List.mem_append_left _ ((loop_mem (hs.sub le)).mp hb)
  · have := mx _ (p.prepend hv av hm)
    simp at this


def Many (G : Edges V) (A : V → Prop) :=
  ∀ x, A x → ∀ y, ∃ z, s(x,z) ∈ G ∧ A z ∧ z ≠ y

lemma ears [Fintype V] {A : V → Prop} (hs : Simple G) (no : NoRing G A)
    (nonempty : ∃ x, A x) (many : Many G A) :
    ∃ x y z, A x ∧ A y ∧ A z ∧ s(x,y) ∈ G ∧ s(x,z) ∈ G ∧ s(y,z) ∈ G ∧
      (∀ v, s(x,v) ∈ G → A v → v = y ∨ v = z) ∧
      (∀ v, s(y,v) ∈ G → A v → v = x ∨ v = z) := by
  obtain ⟨u,hu⟩ := nonempty
  obtain ⟨v,hv,av,_⟩ := many u hu u
  obtain ⟨w,hw,aw,wu⟩ := many v av u
  have init : Along G A [w,v,u] := by
    refine Along.prepend (Along.prepend (x := u) (l := []) ?_ hv av ?_) hw aw ?_
    · unfold Along
      refine ⟨by simp, by simpa using hu, ?_⟩
      intro a t ht; cases ht; simp [line]
    · simp [(hs.ne hv).symm]
    · simp [wu,(hs.ne hw).symm]
  obtain ⟨l,p,mx⟩ := maximize (Along G A) List.length (Fintype.card V)
    ⟨_,init⟩ (fun _ h => h.1.length_le_card)
  have len := mx _ init
  obtain _|⟨x,_|⟨y,_|⟨z,l⟩⟩⟩ := l <;> try simp at len
  have al : A x ∧ A y ∧ A z :=
    ⟨p.2.1 _ (by simp),p.2.1 _ (by simp),p.2.1 _ (by simp)⟩
  have m : ∀ t, Along G A t → t.length ≤ l.length + 3 := by simpa using mx
  have tx := tips hs no p m
  have sub := p.2.2 _ _ rfl
  have xy : s(x,y) ∈ G := sub (by simp [line])
  have yz : s(y,z) ∈ G := sub (by simp [line])
  obtain ⟨v',h',a',n'⟩ := many x al.1 y
  have xz : s(x,z) ∈ G := (tx _ h' a').resolve_left n' ▸ h'
  have pp : Along G A (y :: x :: z :: l) := by
    refine ⟨(List.Perm.swap _ _ _).nodup_iff.mpr p.1,?_,?_⟩
    · intro a ha; apply p.2.1
      simp only [List.mem_cons] at ha ⊢
      tauto
    · intro u t ht; cases ht
      intro e he
      simp only [line, mem_add, mem_edge] at he
      rcases he with rfl|rfl|he
      · rwa [Sym2.eq_swap]
      · exact xz
      exact sub (by simp [line,he])
  exact ⟨x,y,z,al.1,al.2.1,al.2.2,xy,xz,yz,tx,tips hs no pp m⟩

end Majority
