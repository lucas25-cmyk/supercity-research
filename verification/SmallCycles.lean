import SmallMachine
namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth.Diagonal.Fast.Compact
open Finset
set_option maxHeartbeats 2400000
variable {n d : ℕ} {F : Field} {w : ℕ → ℕ} {R : Rect n} {c : Cut n} {P Q : Mask}
def rowCount (n : ℕ) (mini : Bool) := if mini then (n+2)^4 else 4*(n+2)^6
def numMoves (n : ℕ) (mini : Bool) := if mini then 2*(n+2)^5 else 8*(n+2)^10
theorem numSeeds (n : ℕ) (mini : Bool) :
    (seeds n mini).length = rowCount n mini * (2*(n+2)^2) := by
  cases mini <;> simp [seeds,scopes,flags,rowCount,List.length_product,pairs,digits] <;> ring
theorem numSteps (n : ℕ) (mini : Bool) :
    (moves n mini).length = numMoves n mini := by
  cases mini <;> simp [moves,scopes,flags,trials,numMoves,List.length_product,signsLength,pairs,digits] <;> ring
theorem seedTime (i : Seed n) : (seedCode i).length = (n+1)^2+3 := by
  simp [seedCode,points,List.length_product,pow_two]
def buildTicks (n : ℕ) (mini : Bool) (d : ℕ) :=
  4*(n+2)^7 + rowCount n mini * (2*(n+2)^2) * ((n+1)^2 + 3) + 1 +
  d * (4*(n+2)^7 + numMoves n mini * 5 + 1)
theorem buildTime (n : ℕ) (mini : Bool) (d : ℕ) :
    (compileBuild n mini d).length = buildTicks n mini d := by
  induction d with
  | zero =>
    simp only [compileBuild,baseProgram,List.length_append,zeros,List.length_replicate,
      batchTime seedCode _ _ seedTime,numSeeds,List.length_cons,List.length_nil,
      buildTicks,Nat.zero_mul,Nat.add_zero]
  | succ d ih =>
    simp only [compileBuild,layerProgram,List.length_append,ih,zeros,List.length_replicate,
      batchTime moveCode _ 5 (fun _ => rfl),numSteps,List.length_cons,List.length_nil,buildTicks]
    ring
def ticks (n h : ℕ) :=
  let d := min h (limit n)
  buildTicks n false d + 1 + (n+2) * (1 + buildTicks n true d + 1)
theorem codeTime (n h : ℕ) : (program n h).length = ticks n h := by
  have root {d : ℕ} (s : Ix n) : (rootBlock d s).length = 1 + buildTicks n true d + 1 := by
    simp only [rootBlock,List.length_append,buildTime,List.length_cons,List.length_nil]
  simp only [program,List.length_append,buildTime,List.length_cons,List.length_nil,
    batchTime (rootBlock _) _ _ (root (d:=min h (limit n))),digits,List.length_finRange,ticks]

theorem timeBound (n h : ℕ) :
    ticks n h ≤ 80 * (n+2)^10 * (min h (limit n) + 1) := by
  simp only [ticks,buildTicks,numMoves,rowCount,Bool.false_eq_true,if_false,if_true]
  ring_nf
  omega
#print axioms codeTime
#print axioms timeBound
end Audit.PathPeriod.Profile.Windows.Threshold.Depth.Diagonal.Fast.Compact
