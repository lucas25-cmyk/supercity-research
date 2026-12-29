import Encoder4
import Word0
import Word1
import Word2
import Word3
namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth.Advice
open Finset

theorem fourTrees (i : ℕ) (hi : i < 4) :
    Axis 13 (checkedRegion (keeps4 (row4 i)) 0 113 0 113) := by
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl
  · exact word0Tree
  · exact word1Tree
  · exact word2Tree
  · exact word3Tree

/-- All 512 inventories between the right suffix and the full bank.
    There is no hypothesis about a computed support or price table. -/
theorem exactRightPlus (C : Finset ℕ) (r : Ico 80 112 ⊆ C) (s : C ⊆ install 1)
    (m : ℕ) : costCover 112 6 13 m C ↔ 4 ≤ m := by
  constructor
  · rintro ⟨msg,b,x⟩
    exact fewReports (t:=0) (n:=112) (m:=m) rfl msg (fun D => C \ D) b
      (fun _ _ _ h => mem_sdiff.mpr
        ⟨(mem_filter.mp (s (mem_sdiff.mp h).1)).1,(mem_sdiff.mp h).2⟩)
      (fun w a => x w a misses (by simp))
  intro le
  exact ⟨select4,fun D h => lt_of_lt_of_le (selectOK D (memFault.mp h).2).1 le,
    fun w _ => encoderWorks C r s fourTrees w⟩

theorem fullSpectrum (m : ℕ) :
    costCover 112 6 13 m (install 1) ↔ 4 ≤ m :=
  exactRightPlus _ (by intro i h; simp [install,mem_Ico] at *; omega) (Subset.refl _) m

theorem rightSpectrum (m : ℕ) :
    costCover 112 6 13 m (Ico 80 112) ↔ 4 ≤ m :=
  exactRightPlus _ (Subset.refl _) (by intro i h; simp [install,mem_Ico] at *; omega) m

theorem exactBits4 (b : ℕ) :
    costCover 112 6 13 (2^b) (install 1) ↔ 2 ≤ b := by
  rw [fullSpectrum]
  constructor
  · intro h
    by_contra! lt
    rcases (show b=0 ∨ b=1 by omega) with rfl|rfl <;> simp at h
  intro h
  exact Nat.pow_le_pow_right (by decide : 0 < 2) h

#print axioms fourTrees
/-- Even redesigning the initial pool after observing all failures
    cannot improve the alphabet at this deadline. -/
theorem switchSpectrum (m : ℕ) :
    (∃ msg : Finset ℕ → ℕ, ∃ P : Finset ℕ → Finset ℕ,
      (∀ D ∈ faults 112 6, msg D < m) ∧
      (∀ D ∈ faults 112 6, P D ⊆ range 112 \ D) ∧
      ∀ w < m, ∀ F ∈ [hits,misses],
        Axis 13 (joint 112 (code 112 6 msg w) P F)) ↔ 4 ≤ m := by
  constructor
  · rintro ⟨msg,P,b,w,x⟩
    exact fewReports (t:=0) (n:=112) (m:=m) rfl msg P b w
      (fun i a => x i a misses (by simp))
  intro k
  obtain ⟨msg,b,x⟩ := (rightSpectrum m).mpr k
  refine ⟨msg,fun D => Ico 80 112 \ D,b,?_,x⟩
  intro D _ i h
  exact mem_sdiff.mpr ⟨mem_range.mpr (mem_Ico.mp (mem_sdiff.mp h).1).2,(mem_sdiff.mp h).2⟩

#print axioms switchSpectrum
#print axioms exactRightPlus
#print axioms fullSpectrum
#print axioms rightSpectrum
#print axioms exactBits4
end Audit.PathPeriod.Profile.Windows.Threshold.Depth.Advice
