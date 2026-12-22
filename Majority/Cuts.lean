import Majority.Decompose

/-! # Cutting the two circuits / 两条回路的切分
The arithmetic decision is only over residues, with no bound on graph size.
算术判定仅涉及模三余数，图的规模没有上限。 -/
namespace Majority
open Multiset
set_option linter.unusedSectionVars false
variable {V : Type*} [DecidableEq V] {a b c d : V} {Q W G : Edges V}
    {p u v w : ℕ}

def rem3 {α : Type*} (l : List α) := (l.length + 1) % 3

def PairCut (G : Edges V) (a b : V) (u v : ℕ) :=
  ∃ l r, G = path a l b + path a r b ∧ rem3 l = u ∧ rem3 r = v

def Three (G : Edges V) (a b c : V) (u v w : ℕ) :=
  ∃ l m n, G = path a l b + path b m c + path c n a ∧
    rem3 l = u ∧ rem3 m = v ∧ rem3 n = w

lemma Three.rotate (h : Three G a b c u v w) : Three G b c a v w u := by
  obtain ⟨l,m,n,rfl,rfl,rfl,rfl⟩ := h
  exact ⟨m,n,l,by ac_rfl,rfl,rfl,rfl⟩

lemma Three.pair (h : Three G a b c u v w) : PairCut G a b u ((v+w)%3) := by
  obtain ⟨l,m,n,rfl,rfl,rfl,rfl⟩ := h
  exact ⟨l,(m ++ c :: n).reverse,by rw [rev,cut,add_assoc],rfl,by simp [rem3]; omega⟩

lemma Three.total (h : Three G a b c u v w) : G.card % 3 = (u+v+w)%3 := by
  obtain ⟨l,m,n,rfl,rfl,rfl,rfl⟩ := h
  simp only [card_add,size_path,rem3]
  omega

lemma Three.bounds (h : Three G a b c u v w) : u < 3 ∧ v < 3 ∧ w < 3 := by
  obtain ⟨l,m,n,_,rfl,rfl,rfl⟩ := h
  unfold rem3; omega

lemma Tour.cut_pair (t : Tour G) (s : Simple G) (ab : a ≠ b)
    (ha : 0 < deg G a) (hb : 0 < deg G b) :
    ∃ l r, G = path a l b + path b r a := by
  obtain ⟨l,rfl⟩ := t.at_vertex s ha
  obtain ⟨p,q,rfl⟩ := List.append_of_mem
    ((List.mem_cons.mp ((loop_mem s).mp hb)).resolve_left ab.symm)
  exact ⟨p,q,cut _ _ _ _ _⟩

lemma Tour.three (t : Tour G) (s : Simple G) (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c)
    (ha : 0 < deg G a) (hb : 0 < deg G b) (hc : 0 < deg G c) :
    ∃ u v w, Three G a b c u v w := by
  obtain ⟨l,r,rfl⟩ := t.cut_pair s ab ha hb
  rw [deg_add,path_degree s.left,path_degree s.right] at hc
  simp only [if_neg ac.symm,if_neg bc.symm] at hc
  by_cases h : c ∈ r
  · obtain ⟨p,q,rfl⟩ := List.append_of_mem h
    exact ⟨_,_,_,l,p,q,by rw [cut,add_assoc],rfl,rfl,rfl⟩
  have hl : c ∈ l := by
    rw [← List.count_pos_iff]
    rw [List.count_eq_zero_of_not_mem h] at hc
    omega
  obtain ⟨p,q,rfl⟩ := List.append_of_mem hl
  exact ⟨_,_,_,r.reverse,q.reverse,p.reverse,by rw [cut,rev,rev,rev]; ac_rfl,rfl,rfl,rfl⟩

def Rows4 (r : List ℕ) : Prop :=
  r = [0,0,0,1] ∨ r = [0,0,2,2] ∨ r = [0,1,2,2] ∨ r = [1,1,1,2]

def Four (G : Edges V) :=
  ∃ (a b : V) (l m n t : List V), G = path a l b + path a m b + path a n b + path a t b ∧
    Rows4 [rem3 l,rem3 m,rem3 n,rem3 t]

def Rows6 (p u v w : ℕ) : Prop :=
  (p = 1 ∧ u = 1 ∧ v = 2 ∧ w = 1) ∨
  (p = 2 ∧ u = 0 ∧ v = 0 ∧ w = 0) ∨
  (p = 2 ∧ u = 0 ∧ v = 1 ∧ w = 1)

def Six (G : Edges V) :=
  ∃ Q W a b c p u v w, G = Q + W ∧ Three Q a b c 1 2 p ∧ Three W a b c u v w ∧
    Rows6 p u v w

def Fits (l : List ℕ) : Prop :=
  l.Perm [0,0,0,1] ∨ l.Perm [0,0,2,2] ∨ l.Perm [0,1,2,2] ∨ l.Perm [1,1,1,2]

instance (l : List ℕ) : Decidable (Fits l) := by unfold Fits; infer_instance
instance (p u v w : ℕ) : Decidable (Rows6 p u v w) := by unfold Rows6; infer_instance

lemma lift_perm {α β : Type*} (f : α → β) {l : List α} {r : List β}
    (h : (l.map f).Perm r) : ∃ s, l.Perm s ∧ s.map f = r := by
  suffices ∀ a b : List β, a.Perm b → ∀ t : List α, t.map f = a → ∃ s : List α, t.Perm s ∧ s.map f = b from
    this _ _ h l rfl
  intro a b h
  induction h with
  | nil => intro t ht; exact ⟨t,.refl _,ht⟩
  | cons x _ ih =>
    intro t ht
    obtain ⟨y,l,rfl,rfl,hl⟩ := List.map_eq_cons_iff.mp ht
    obtain ⟨s,ps,rfl⟩ := ih l hl
    exact ⟨y::s,.cons _ ps,rfl⟩
  | swap x y l =>
    intro t ht
    obtain ⟨a,u,rfl,rfl,hu⟩ := List.map_eq_cons_iff.mp ht
    obtain ⟨b,v,rfl,rfl,rfl⟩ := List.map_eq_cons_iff.mp hu
    exact ⟨b::a::v,.swap _ _ _,rfl⟩
  | trans _ _ ih jh =>
    intro t ht
    obtain ⟨s,ps,hs⟩ := ih t ht
    obtain ⟨v,pv,hv⟩ := jh s hs
    exact ⟨v,ps.trans pv,hv⟩

lemma four_of_pairs {i j k l : ℕ} (h : PairCut Q a b i j)
    (g : PairCut W a b k l) (f : Fits [i,j,k,l]) : Four (Q+W) := by
  obtain ⟨x,y,rfl,rfl,rfl⟩ := h
  obtain ⟨z,t,rfl,rfl,rfl⟩ := g
  have ex : ∃ r, ([x,y,z,t].map rem3).Perm r ∧ Rows4 r := by
    rcases f with f|f|f|f
    · exact ⟨_,f,.inl rfl⟩
    · exact ⟨_,f,.inr (.inl rfl)⟩
    · exact ⟨_,f,.inr (.inr (.inl rfl))⟩
    · exact ⟨_,f,.inr (.inr (.inr rfl))⟩
  obtain ⟨r,pr,good⟩ := ex
  obtain ⟨s,hp,rfl⟩ := lift_perm rem3 pr
  have ll := hp.length_eq.symm
  obtain _|⟨x',_|⟨y',_|⟨z',_|⟨t',_|⟨u',v'⟩⟩⟩⟩⟩ := s <;> try simp at ll
  refine ⟨a,b,x',y',z',t',?_,good⟩
  simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,add_assoc]
    using (hp.map (fun l => path a l b)).sum_eq

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
-- The three pair cuts and then the ordered three-point cut. All 81 residue tuples.
lemma arithmetic : ∀ (p u v w : Fin 3),
    ((p:ℕ)+u+v+w)%3 ≠ 0 →
    (p.val = 1 → (u.val+v+w)%3 ≠ 0) →
    Fits [1,(2+p.val)%3,u.val,(v.val+w)%3] ∨
    Fits [2,(p.val+1)%3,v.val,(w.val+u)%3] ∨
    Fits [p.val,0,w.val,(u.val+v)%3] ∨ Rows6 p u v w := by
  decide +kernel


lemma zero_cut (t : Tour Q) (hs : Simple Q) (p1 : Q.card%3 = 1) (q0 : W.card%3 = 0)
    (ab : a ≠ b) (ha : 0 < deg Q a) (hb : 0 < deg Q b)
    (h : PairCut W a b 0 v) : Four (Q+W) := by
  obtain ⟨l,r,eq⟩ := t.cut_pair hs ab ha hb
  have f : PairCut Q a b (rem3 l) (rem3 r) :=
    ⟨l,r.reverse,by rw [rev,← eq],rfl,by simp [rem3]⟩
  apply four_of_pairs f h
  obtain ⟨s,u,rfl,h0,rfl⟩ := h
  rw [eq,card_add,size_path,size_path] at p1
  rw [card_add,size_path,size_path] at q0
  have hu : rem3 u = 0 := by unfold rem3 at *; omega
  rw [hu]
  have pp : (rem3 l = 0 ∧ rem3 r = 1) ∨ (rem3 l = 1 ∧ rem3 r = 0) ∨
      (rem3 l = 2 ∧ rem3 r = 2) := by unfold rem3; omega
  rcases pp with ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩ <;> rw [i,j] <;> decide

lemma insert_four (h : ∀ v, 0 < deg Q v → ∀ w, 0 < deg Q w → v ≠ w →
      ∀ l r, W = path v l w + path w r v → rem3 l ≠ 0)
    (ha : 0 < deg Q a) (hb : 0 < deg Q b) (hc : 0 < deg Q c) (hd : 0 < deg Q d)
    (ad : a ≠ d) (bd : b ≠ d) (cd : c ≠ d)
    {l m n : List V} (eq : W = path a l b + path b m c + path c n a)
    (same : rem3 l = rem3 m) (nz : rem3 l ≠ 0) (hm : d ∈ l) : False := by
  obtain ⟨i,j,rfl⟩ := List.append_of_mem hm
  rw [cut] at eq
  have t1 := h a ha d hd ad i (j ++ b :: (m ++ c :: n)) (by rw [cut,cut,eq]; ac_rfl)
  have t2 := h d hd b hb bd.symm j (m ++ c :: (n ++ a :: i)) (by rw [cut,cut,eq]; ac_rfl)
  have t3 := h d hd c hc cd.symm (j ++ b :: m) (n ++ a :: i) (by rw [cut,cut,eq]; ac_rfl)
  have step (a b : List V) (v : V) :
      rem3 (a ++ v :: b) = (rem3 a + rem3 b) % 3 := by
    unfold rem3
    rw [← Nat.add_mod]
    simp only [List.length_append,List.length_cons]
    congr 1; omega
  rw [step] at t3 same nz
  have mi : rem3 i < 3 := Nat.mod_lt _ (by decide)
  have mj : rem3 j < 3 := Nat.mod_lt _ (by decide)
  rw [← same] at t3
  have cases : ∀ i j : Fin 3, i.val ≠ 0 → j.val ≠ 0 → (i.val+j.val)%3 ≠ 0 →
      (j.val+(i.val+j.val)%3)%3 = 0 := by decide
  exact t3 (cases ⟨_,mi⟩ ⟨_,mj⟩ t1 t2 nz)

lemma pigeon (ts : Tour Q) (sq : Simple Q) (pq : Q.card%3 = 1)
    (sw : Simple W) (pw : W.card%3 = 0)
    (ha : 0 < deg Q a) (hb : 0 < deg Q b) (hc : 0 < deg Q c) (hd : 0 < deg Q d)
    (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) (ad : a ≠ d) (bd : b ≠ d) (cd : c ≠ d)
    (wd : 0 < deg W d) (t : Three W a b c u v w) : Four (Q+W) := by
  by_contra n
  have h : ∀ v, 0 < deg Q v → ∀ w, 0 < deg Q w → v ≠ w →
      ∀ l r, W = path v l w + path w r v → rem3 l ≠ 0 := by
    intro v hv w hw ne l r he hr
    exact n (zero_cut (v := rem3 r) ts sq pq pw ne hv hw
      ⟨l,r.reverse,by rw [he,rev],hr,by simp [rem3]⟩)
  obtain ⟨l,m,o,eq,rfl,rfl,rfl⟩ := t
  have i := h a ha b hb ab l (m ++ c :: o) (by rw [cut,eq,add_assoc])
  have j := h b hb c hc bc m (o ++ a :: l) (by rw [cut,eq]; ac_rfl)
  have k := h c hc a ha ac.symm o (l ++ b :: m) (by rw [cut,eq]; ac_rfl)
  have eq' : W = path a (l ++ b :: (m ++ c :: o)) a := by rw [cut,cut,eq,add_assoc]
  rw [eq'] at sw wd
  rw [loop_mem sw] at wd
  simp only [List.mem_cons,List.mem_append,Ne.symm ad,Ne.symm bd,Ne.symm cd,false_or] at wd
  have same : rem3 l = rem3 m ∧ rem3 m = rem3 o := by
    simp only [eq,card_add,size_path] at pw
    unfold rem3 at i j k ⊢; omega
  rcases wd with h1|h2|h3
  · exact insert_four h ha hb hc hd ad bd cd eq same.1 i h1
  · exact insert_four h hb hc ha hd bd cd ad
      (by rw [eq]; ac_rfl) same.2 j h2
  · exact insert_four h hc ha hb hd cd ad bd
      (by rw [eq]; ac_rfl) (same.1.trans same.2).symm k h3

theorem seven_cuts (sq : Simple Q) (sw : Simple W) (r : Ring Q) (t : Tour W)
    (shared : Inside (fun v => 0 < deg W v) Q) (nr : (Q+W).card%3 ≠ 0) :
    Four (Q+W) ∨ Six (Q+W) := by
  obtain ⟨⟨a,l,rfl⟩,len,cap⟩ := r
  have nd : (a :: l).Nodup := by
    rw [List.nodup_iff_count_le_one]
    intro x; specialize cap x; rw [loop_deg sq] at cap; omega
  obtain _|⟨b,_|⟨d,_|⟨c,l⟩⟩⟩ := l <;> try simp at len
  let E := path a (b :: d :: c :: l) a
  have h : Three E a b c 1 2 (rem3 l) := ⟨[],[d],l,by simp [E,path,add_assoc],rfl,rfl,rfl⟩
  have ha : 0 < deg E a := (loop_mem sq).mpr (by simp)
  have hb : 0 < deg E b := (loop_mem sq).mpr (by simp)
  have hc : 0 < deg E c := (loop_mem sq).mpr (by simp)
  have hd : 0 < deg E d := (loop_mem sq).mpr (by simp)
  simp only [List.nodup_cons,List.mem_cons,not_or] at nd
  have ab := nd.1.1
  have ac := nd.1.2.2.1
  have bc := nd.2.1.2.1
  obtain ⟨u,v,w,g⟩ := t.three sw ab bc ac (shared _ ha) (shared _ hb) (shared _ hc)
  by_cases ex : E.card%3 = 1 ∧ W.card%3 = 0
  · exact .inl (pigeon ⟨_,_,rfl⟩ sq ex.1 sw ex.2 ha hb hc hd ab bc ac nd.1.2.1
      nd.2.1.1 (Ne.symm nd.2.2.1.1) (shared _ hd) g)
  have tot := h.total
  have tot' := g.total
  change (E+W).card%3 ≠ 0 at nr
  rw [card_add] at nr
  obtain ⟨hu,hv,hw⟩ := g.bounds
  have hp := h.bounds.2.2
  have cases4 := arithmetic ⟨_,hp⟩ ⟨u,hu⟩ ⟨v,hv⟩ ⟨w,hw⟩
  have total : (rem3 l+u+v+w)%3 ≠ 0 := by
    rw [Nat.add_mod] at nr
    rw [tot,tot'] at nr
    have eu : (1+2+rem3 l)%3 = rem3 l := by omega
    rw [eu] at nr
    rw [show rem3 l+u+v+w = rem3 l + (u+v+w) by omega, Nat.add_mod, Nat.mod_eq_of_lt hp]
    exact nr
  have alt : rem3 l = 1 → (u+v+w)%3 ≠ 0 := by omega
  rcases cases4 total alt with f|f|f|f
  · exact .inl (four_of_pairs h.pair g.pair f)
  · exact .inl (four_of_pairs h.rotate.pair g.rotate.pair f)
  · exact .inl (four_of_pairs h.rotate.rotate.pair g.rotate.rotate.pair f)
  · exact .inr ⟨_,_,_,_,_,_,_,_,_,rfl,h,g,f⟩

end Majority
