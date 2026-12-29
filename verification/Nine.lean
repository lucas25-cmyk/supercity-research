import Savings
namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth
open Finset
def wiredExample : Finset ℕ := {1,20,21,22,23,24,25,26,27}
theorem sharpNine : wiredExample ⊆ range 28 ∧ wiredExample.card = 9 ∧
    wired 28 8 wiredExample ∧
    ∀ P, P ⊆ range 28 → wired 28 8 P → 9 ≤ P.card := by
  have p : frame 0 wiredExample := by unfold frame; decide
  have e : wiredExample.card = 9 := by decide
  refine ⟨p.1,e,(nine _ p).mpr e.ge,?_⟩
  intro P u v
  have g := lowerWires 0 u v
  norm_num at g
  omega
theorem firstNineFail : ¬ wired 28 8 (range 9) := by
  intro h
  have f : Axis 9 (fun x y => x+y < 28) := by
    apply Axis.row 9
    · apply restrictAxis h.1
      rintro x y ⟨p,m⟩
      exact ⟨x,mem_range.mpr m,le_rfl,p⟩
    apply restrictAxis h.2
    rintro x y ⟨p,m⟩
    exact Or.inr ⟨p,by simp;omega,by simp;omega⟩
  have l := fourteen 1 (a:=0) (b:=0) f (by intro x y p; simp;omega)
  norm_num at l
#print axioms sharpNine
#print axioms firstNineFail
end Audit.PathPeriod.Profile.Windows.Threshold.Depth
