import Coded
namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth.Advice
open Finset
set_option maxHeartbeats 1500000

-- At the intermediate deadline each report must exclude some nonempty output.
-- To defeat a specified report it suffices to disable those two endpoints.
theorem fewReports {n t m : ℕ} (sz : n=112*2^t) (msg : Finset ℕ → ℕ)
    (P : Finset ℕ → Finset ℕ)
    (budget : ∀ D ∈ faults n (6*2^t), msg D < m)
    (wire : ∀ D ∈ faults n (6*2^t), P D ⊆ range n \ D)
    (dec : ∀ w < m, Axis (2*t+13) (joint n (code n (6*2^t) msg w) P misses)) :
    3*2^t < m := by
  classical
  let fail := faults n (6*2^t)
  have block (w : ℕ) (a : w<m) : ∃ T : Finset ℕ, T ⊆ range n ∧ T.card ≤ 2 ∧
      ∀ D ∈ fail, T ⊆ D → msg D ≠ w := by
    by_contra! h
    have v := fourteen (t+3) (a:=0) (b:=0) (dec w a) (by
      intro x y u
      rw [show 14*2^(t+3)=n by rw [sz,pow_add];ring] at u
      let T : Finset ℕ := {x,n-1-y}
      have sub : T ⊆ range n := by
        intro i f
        simp [T] at f
        exact mem_range.mpr (by omega)
      have size : T.card ≤ 2 := (card_insert_le ..).trans (by simp)
      obtain ⟨D,d,j,e⟩ := h T sub size
      have sk (p) (z : p ∈ T) : p∉P D := fun r => (mem_sdiff.mp (wire D d r)).2 (j z)
      simp only [zero_add]
      exact ⟨D,mem_filter.mpr ⟨d,e⟩,Or.inr ⟨u,sk x (by simp [T]),sk (n-1-y) (by simp [T])⟩⟩)
    omega
  let T (w : ℕ) := if h : w<m then (block w h).choose else ∅
  have spec (w : ℕ) (a : w ∈ range m) : T w ⊆ range n ∧ (T w).card ≤ 2 ∧
      ∀ D ∈ fail, T w ⊆ D → msg D ≠ w := by
    simp only [T,dif_pos (mem_range.mp a)]
    exact (block w (mem_range.mp a)).choose_spec
  let D := (range m).biUnion T
  by_contra! h
  have d : D ∈ fail := by
    apply memFault.mpr
    constructor
    · intro p a
      obtain ⟨w,b,c⟩ := mem_biUnion.mp a
      exact (spec w b).1 c
    · apply le_trans (card_biUnion_le_card_mul (range m) T 2 fun w e => (spec w e).2.1)
      rw [card_range]
      omega
  have b := mem_range.mpr (budget D d)
  exact (spec _ b).2.2 D d (fun _ z => mem_biUnion.mpr ⟨_,b,z⟩) rfl

#print axioms fewReports
end Audit.PathPeriod.Profile.Windows.Threshold.Depth.Advice
