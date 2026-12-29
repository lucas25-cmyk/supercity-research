import Omit
import BankFloor
namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth.Advice
open Finset

/-- The positive direction is unconditional. For the negative direction
    the two external tables are explicit parameters, never axioms. -/
theorem omitExact (table : CliqueTable4) (wt : WindowTable) :
    costCover 112 6 13 5 omitBank ∧ ¬ costCover 112 6 13 4 omitBank := by
  refine ⟨omitFive, fun h => ?_⟩
  have sub : omitBank ⊆ Ico 80 112 := by
    intro i hi
    simp [omitBank] at hi ⊢
    omega
  have no : 82 ∉ omitBank := by decide +kernel
  exact no ((windowFloor table wt sub h).2 omitSize)

#print axioms omitExact

/-- Reuse the same alphabet inside any larger one. Unused
    messages have an empty joint answer region. -/
theorem padReports {R : Finset ℕ} {m k : ℕ} (le : m ≤ k)
    (a : costCover 112 6 13 m R) : costCover 112 6 13 k R := by
  obtain ⟨msg,size,trees⟩ := a
  refine ⟨msg,fun D p => lt_of_lt_of_le (size D p) le,?_⟩
  intro w hw F hF
  by_cases use : w < m
  · exact trees _ use F hF
  apply restrictAxis fullHit13
  rintro x y ⟨D,z,_⟩
  obtain ⟨q,rfl⟩ := mem_filter.mp z
  exact (use (size D q)).elim

theorem omitSpectrum (table : CliqueTable4) (wt : WindowTable) (m : ℕ) :
    costCover 112 6 13 m omitBank ↔ 5 ≤ m := by
  refine ⟨?_,fun h => padReports h omitFive⟩
  intro a
  by_contra e
  exact (omitExact table wt).2 (padReports (by omega) a)

#print axioms padReports
#print axioms omitSpectrum
end Audit.PathPeriod.Profile.Windows.Threshold.Depth.Advice
