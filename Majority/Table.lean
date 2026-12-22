import Majority.Segment

/-! # The seven templates / 七行染色表
Each application of useRow certifies a period for one oriented segment.
Each ac_rfl collects exactly the endpoint colours stipulated in the paper.
对每段检验三色周期，再用加法交换律核对接合点的颜色重数。 -/
namespace Majority
variable {V : Type*} [DecidableEq V] {a b c : V} {G : Edges V} {l : List V}
    {B : Score V} {s t : Color} {r : ℕ}

def joint (a : V) (s : Color) : Score V :=
  fee a 0 + fee a 1 + fee a 2 + fee a s

lemma joint_value (a v : V) (s k : Color) :
    joint a s v k = if v = a ∧ s ≠ k then 2 else 0 := by
  by_cases h : v = a
  · subst v
    fin_cases k <;> simp [joint,fee,sign] <;> split_ifs <;> simp_all
  simp [joint,fee,h]

lemma joint_nonneg (a : V) (s : Color) : (0 : Score V) ≤ joint a s := by
  intro v k
  rw [joint_value]
  change (0 : ℤ) ≤ _
  split <;> decide

lemma guard_joint (h : joint a s ≤ B) (x : Color) : guardAt B a s x := by
  intro k
  apply le_trans _ (h a k)
  rw [joint_value]
  split_ifs <;> grind

lemma useRow (hs : Simple (path a l b)) (ha : joint a s ≤ B) (hb : joint b t ≤ B)
    (ne : s ≠ t) (hr : rem3 l = r) (x last : Color)
    (cert : ∃ y z, Layout r s t x y z last) :
    Tile (path a l b) (fee a x + fee b last) B := by
  obtain ⟨y,z,h⟩ := cert
  have nonneg := (joint_nonneg a s).trans ha
  apply segment hs (hr.symm ▸ h) (guard_joint ha x) (guard_joint hb last)
  · exact fun v _ k => nonneg v k
  exact fun _ => ⟨ne,nonneg a⟩

lemma solveFour (hs : Simple G) (f : Four G) : Solved G := by
  obtain ⟨a,b,l,m,n,o,rfl,rows⟩ := f
  let B := joint a 0 + joint b 1
  have ha : joint a 0 ≤ B := by
    intro v k
    exact le_add_of_nonneg_right (joint_nonneg b 1 v k)
  have hb : joint b 1 ≤ B := by
    intro v k
    exact le_add_of_nonneg_left (joint_nonneg a 0 v k)
  rcases rows with row|row|row|row <;>
    simp only [List.cons.injEq,and_true] at row <;>
    obtain ⟨r1,r2,r3,r4⟩ := row
  · have p1 := useRow hs.left.left.left ha hb (by decide) r1 0 1 (by decide)
    have p2 := useRow hs.left.left.right ha hb (by decide) r2 1 0 (by decide)
    have p3 := useRow hs.left.right ha hb (by decide) r3 0 1 (by decide)
    have p4 := useRow hs.right ha hb (by decide) r4 2 2 (by decide)
    apply (Tile.join hs (Tile.join hs.left (Tile.join hs.left.left p1 p2) p3) p4).finish
    exact le_of_eq (by unfold B joint; ac_rfl)
  · have p1 := useRow hs.left.left.left ha hb (by decide) r1 0 1 (by decide)
    have p2 := useRow hs.left.left.right ha hb (by decide) r2 1 0 (by decide)
    have p3 := useRow hs.left.right ha hb (by decide) r3 0 2 (by decide)
    have p4 := useRow hs.right ha hb (by decide) r4 2 1 (by decide)
    apply (Tile.join hs (Tile.join hs.left (Tile.join hs.left.left p1 p2) p3) p4).finish
    exact le_of_eq (by unfold B joint; ac_rfl)
  · have p1 := useRow hs.left.left.left ha hb (by decide) r1 1 0 (by decide)
    have p2 := useRow hs.left.left.right ha hb (by decide) r2 2 2 (by decide)
    have p3 := useRow hs.left.right ha hb (by decide) r3 0 1 (by decide)
    have p4 := useRow hs.right ha hb (by decide) r4 0 1 (by decide)
    apply (Tile.join hs (Tile.join hs.left (Tile.join hs.left.left p1 p2) p3) p4).finish
    exact le_of_eq (by unfold B joint; ac_rfl)
  · have p1 := useRow hs.left.left.left ha hb (by decide) r1 0 0 (by decide)
    have p2 := useRow hs.left.left.right ha hb (by decide) r2 1 1 (by decide)
    have p3 := useRow hs.left.right ha hb (by decide) r3 2 2 (by decide)
    have p4 := useRow hs.right ha hb (by decide) r4 0 1 (by decide)
    apply (Tile.join hs (Tile.join hs.left (Tile.join hs.left.left p1 p2) p3) p4).finish
    exact le_of_eq (by unfold B joint; ac_rfl)

lemma solveSix (hs : Simple G) (f : Six G) : Solved G := by
  obtain ⟨Q,W,a,b,c,p,u,v,w,rfl,h,g,cases6⟩ := f
  obtain ⟨l,m,n,rfl,r1,r2,r3⟩ := h
  obtain ⟨i,j,k,rfl,r4,r5,r6⟩ := g
  let B := joint a 0 + joint b 1 + joint c 2
  have ha : joint a 0 ≤ B := by
    intro v k
    exact le_trans (le_add_of_nonneg_right (joint_nonneg b 1 v k))
      (le_add_of_nonneg_right (joint_nonneg c 2 v k))
  have hb : joint b 1 ≤ B := by
    intro v k
    exact le_trans (le_add_of_nonneg_left (joint_nonneg a 0 v k))
      (le_add_of_nonneg_right (joint_nonneg c 2 v k))
  have hc : joint c 2 ≤ B := by
    intro v k
    exact le_add_of_nonneg_left (add_nonneg (joint_nonneg a 0 v k) (joint_nonneg b 1 v k))
  rcases cases6 with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · have p1 := useRow hs.left.left.left ha hb (by decide) r1 0 0 (by decide)
    have p2 := useRow hs.left.left.right hb hc (by decide) r2 1 2 (by decide)
    have p3 := useRow hs.left.right hc ha (by decide) r3 0 0 (by decide)
    have p4 := useRow hs.right.left.left ha hb (by decide) r4 2 2 (by decide)
    have p5 := useRow hs.right.left.right hb hc (by decide) r5 1 2 (by decide)
    have p6 := useRow hs.right.right hc ha (by decide) r6 1 1 (by decide)
    apply (Tile.join hs (Tile.join hs.left (Tile.join hs.left.left p1 p2) p3)
      (Tile.join hs.right (Tile.join hs.right.left p4 p5) p6)).finish
    exact le_of_eq (by unfold B joint; ac_rfl)
  · have p1 := useRow hs.left.left.left ha hb (by decide) r1 0 0 (by decide)
    have p2 := useRow hs.left.left.right hb hc (by decide) r2 1 2 (by decide)
    have p3 := useRow hs.left.right hc ha (by decide) r3 2 1 (by decide)
    have p4 := useRow hs.right.left.left ha hb (by decide) r4 0 1 (by decide)
    have p5 := useRow hs.right.left.right hb hc (by decide) r5 2 1 (by decide)
    have p6 := useRow hs.right.right hc ha (by decide) r6 0 2 (by decide)
    apply (Tile.join hs (Tile.join hs.left (Tile.join hs.left.left p1 p2) p3)
      (Tile.join hs.right (Tile.join hs.right.left p4 p5) p6)).finish
    exact le_of_eq (by unfold B joint; ac_rfl)
  · have p1 := useRow hs.left.left.left ha hb (by decide) r1 2 2 (by decide)
    have p2 := useRow hs.left.left.right hb hc (by decide) r2 0 2 (by decide)
    have p3 := useRow hs.left.right hc ha (by decide) r3 2 1 (by decide)
    have p4 := useRow hs.right.left.left ha hb (by decide) r4 0 1 (by decide)
    have p5 := useRow hs.right.left.right hb hc (by decide) r5 1 1 (by decide)
    have p6 := useRow hs.right.right hc ha (by decide) r6 0 0 (by decide)
    apply (Tile.join hs (Tile.join hs.left (Tile.join hs.left.left p1 p2) p3)
      (Tile.join hs.right (Tile.join hs.right.left p4 p5) p6)).finish
    exact le_of_eq (by unfold B joint; ac_rfl)

end Majority
