import ThinTrees
namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth.Advice
open Finset
set_option maxHeartbeats 2200000

def thinBank := (range 112).filter (fun i => i<9 ∨ smallA i ∨ smallB i)

theorem thinSize : thinBank.card = 29 := by decide +kernel

theorem thinSub : thinBank ⊆ install 1 := by
  intro i h
  simp [thinBank,smallA,smallB,install] at *
  omega

def thinBucket (j : ℕ) : Finset ℕ :=
  if j<3 then Ico (3*j) (3*j+3)
  else (range 112).filter (fun i => if j=3 then smallA i else smallB i)

theorem thinBucketSub (j : ℕ) (h : j<5) : thinBucket j ⊆ thinBank := by
  intro i z
  simp only [thinBucket,thinBank,mem_filter,mem_range,smallA,smallB] at *
  split_ifs at z <;> simp at z ⊢ <;> omega

theorem thinReport (D : Finset ℕ) (hd : D.card ≤ 6) :
    ∃ j < 5, (D ∩ thinBucket j).card ≤ (if j<3 then 0 else 1) := by
  classical
  have sep : ∀ j ∈ range 5, ∀ k ∈ range 5, j≠k → Disjoint (D ∩ thinBucket j) (D ∩ thinBucket k) := by
    intro j a k b ne
    apply disjoint_left.mpr
    intro i v w
    have x := (mem_inter.mp v).2
    have y := (mem_inter.mp w).2
    simp only [thinBucket,smallA,smallB] at x y
    rw [mem_range] at a b
    split_ifs at x y <;> simp at x y <;> omega
  let f (j : ℕ) := D ∩ thinBucket j
  have bound : ∑ j ∈ range 5, (f j).card ≤ D.card := by
    rw [← card_biUnion (s:=range 5) (t:=f) (fun i a j b ne => sep i a j b ne)]
    apply card_le_card
    intro i h
    obtain ⟨j,_,v⟩ := mem_biUnion.mp h
    exact (mem_inter.mp v).1
  by_contra! h
  have ge : ∑ j ∈ range 5, (if j<3 then 1 else 2 : ℕ) ≤ ∑ j ∈ range 5, (f j).card := by
    apply sum_le_sum
    intro i a
    have z := h i (mem_range.mp a)
    unfold f
    split_ifs at z ⊢ <;> omega
  have t : ∑ j ∈ range 5, (if j<3 then 1 else 2 : ℕ) = 7 := by decide +kernel
  omega

theorem thinOK (g : ℕ → Bool) (T : Axis 13 (checkedRegion (keep 112 g) 0 113 0 113))
    (j : ℕ) (h : j<5) (a : ∀ i, g i = true → i ∈ thinBucket j)
    (L : Finset (Finset ℕ)) (b : ∀ D ∈ L, (D ∩ thinBucket j).card ≤ 1) :
    Axis 13 (joint 112 L (fun D => thinBank \ D) misses) := by
  apply restrictAxis T
  rintro x y ⟨D,hd,w⟩
  rcases w with ⟨rfl,rfl⟩|⟨xy,u,v⟩
  · simp [checkedRegion,keep]
  have inj (i k : ℕ) (p : i ∉ thinBank \ D) (q : k ∉ thinBank \ D)
      (s : g i) (t : g k) : i=k := by
    have mem (z : ℕ) (r : z ∉ thinBank \ D) (w : g z) : z ∈ D ∩ thinBucket j := by
      refine mem_inter.mpr ⟨?_,a z w⟩
      exact by_contra fun e => r (mem_sdiff.mpr ⟨thinBucketSub j h (a z w),e⟩)
    exact card_le_one.mp (b D hd) i (mem i p s) k (mem k q t)
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  simp only [keep,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',
    Bool.eq_false_iff,beq_iff_eq]
  right
  refine ⟨xy,?_⟩
  intro z
  simp only [Bool.and_eq_true,decide_eq_true_eq] at z
  obtain ⟨⟨l,gx⟩,gy⟩ := z
  exact (Nat.ne_of_lt l) (inj _ _ u v gx gy)

theorem thinFive : costCover 112 6 13 5 (thinBank) := by
  classical
  let msg (D : Finset ℕ) := if d : D.card ≤ 6 then (thinReport D d).choose else 0
  have spec (D) (h : D ∈ faults 112 6) : msg D < 5 ∧
      (D ∩ thinBucket (msg D)).card ≤ (if msg D < 3 then 0 else 1) := by
    simp only [msg,dif_pos (memFault.mp h).2]
    exact (thinReport D (memFault.mp h).2).choose_spec
  refine ⟨msg,fun D h => (spec D h).1,?_⟩
  intro w hw F hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl
  · apply restrictAxis fullHit13
    rintro x y ⟨D,_,i,z,e⟩
    exact ⟨i,thinSub (mem_sdiff.mp z).1,e⟩
  have b (D) (h : D ∈ code 112 6 msg w) :
      (D ∩ thinBucket w).card ≤ (if w<3 then 0 else 1) := by
    obtain ⟨z,rfl⟩ := mem_filter.mp h
    exact (spec D z).2
  by_cases low : w<3
  · have tree : Axis 13 (misses 112 (thinBucket w)) := by
      have sub : thinBucket w ⊆ range 112 := (thinBucketSub w hw).trans (filter_subset ..)
      apply (compress sub).mpr
      rw [thinBucket,if_pos low,Nat.card_Ico,show 3*w+3-3*w=3 by omega]
      exact shortOK
    apply restrictAxis tree
    rintro x y ⟨D,z,a⟩
    have incl : thinBucket w ⊆ thinBank \ D := by
      intro i s
      refine mem_sdiff.mpr ⟨thinBucketSub w hw s,fun k => ?_⟩
      have u := b D z
      rw [if_pos low] at u
      exact (Nat.not_lt_of_ge u) (card_pos.mpr ⟨i,mem_inter.mpr ⟨k,s⟩⟩)
    rcases a with h|⟨f,l,r⟩
    · exact Or.inl h
    exact Or.inr ⟨f,fun t => l (incl t),fun t => r (incl t)⟩
  have bound (D) (h : D ∈ code 112 6 msg w) : (D ∩ thinBucket w).card ≤ 1 := by
    simpa only [if_neg low] using b D h
  rcases (show w=3 ∨ w=4 by omega) with rfl|rfl
  · exact thinOK smallA thinATree 3 hw (by simp [thinBucket,smallA];omega) _ bound
  · exact thinOK smallB thinBTree 4 hw (by
    intro i z
    simp only [thinBucket,show ¬4<3 by decide,show (4:ℕ)≠3 by decide,if_false,mem_filter,mem_range]
    exact ⟨by simp [smallB] at z; omega,z⟩) _ bound

#print axioms thinSize
#print axioms thinSub
#print axioms thinFive
end Audit.PathPeriod.Profile.Windows.Threshold.Depth.Advice
