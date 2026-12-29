import Schedule
namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth.Diagonal.Fast
open Finset
set_option maxHeartbeats 2400000
variable {n d : ℕ} {F : Field} {w : ℕ → ℕ} {R : Rect n} {E : Pair n} {P : Mask} {s : Sig n}

theorem batchTime {I : Type} (emit : I → Code n) (xs : List I) (j : ℕ)
    (h : ∀ i, (emit i).length = j) : (batch emit xs).length = xs.length * j := by
  induction xs with
  | nil => simp [batch]
  | cons i l ih => rw [splitBatch,List.length_append,ih,h,List.length_cons,Nat.succ_mul]
def rowCount (n : ℕ) (mini : Bool) := if mini then (n+2)^4 else (n+2)^6
def numMoves (n : ℕ) (mini : Bool) := if mini then 2*(n+2)^5 else 2*(n+2)^13
theorem numSeeds (n : ℕ) (mini : Bool) :
    (seeds n mini).length = rowCount n mini * (n+2)^3 := by
  cases mini <;> simp [seeds,scopes,rowCount,List.length_product,signsLength,pairs,digits] <;> ring
theorem numSteps (n : ℕ) (mini : Bool) :
    (moves n mini).length = numMoves n mini := by
  cases mini <;> simp [moves,scopes,sigs,numMoves,List.length_product,signsLength,pairs,digits] <;> ring
theorem seedTime (i : Seed n) : (seedCode i).length = (n+1)^2+3 := by
  simp [seedCode,points,List.length_product,pow_two]
def buildTicks (n : ℕ) (mini : Bool) (d : ℕ) :=
  (n+2)^9 + rowCount n mini * (n+2)^3 * ((n+1)^2 + 3) + 1 +
  d * ((n+2)^9 + numMoves n mini * 5 + 1)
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
  buildTicks n false d + 1 + (n+2)^3 * (1 + buildTicks n true d + 1)
theorem codeTime (n h : ℕ) : (program n h).length = ticks n h := by
  have root {d : ℕ} (s : Sig n) : (rootBlock d s).length = 1 + buildTicks n true d + 1 := by
    simp only [rootBlock,List.length_append,buildTime,List.length_cons,List.length_nil]
  simp only [program,List.length_append,buildTime,List.length_cons,List.length_nil,
    batchTime (rootBlock _) _ _ (root (d:=min h (limit n))),signsLength,ticks]

def runFor (F : Field) (w : ℕ → ℕ) : ℕ → Code n → State n → Option (State n)
  | _, [], a => some a
  | 0, _::_, _ => none
  | t+1, i::l, a => runFor F w t l (tick F w a i)
theorem fuel (F : Field) (w : ℕ → ℕ) (t : ℕ) (c : Code n) (a : State n) :
    runFor F w t c a = if c.length ≤ t then some (exec F w a c) else none := by
  induction c generalizing a t with
  | nil => simp [runFor,exec]
  | cons i l ih =>
    cases t with
    | zero => simp [runFor]
    | succ t => simp [runFor,ih,exec]
def simulate (F : Field) (n h : ℕ) (w : ℕ → ℕ) (t : ℕ) :=
  (runFor F w t (program n h) (emptyState n)).map (fun a => a.frame.incumbent)
theorem exactCycles (F : Field) (n h : ℕ) (w : ℕ → ℕ) (t : ℕ) :
    simulate F n h w t = if ticks n h ≤ t then some (fast F n w h) else none := by
  rw [simulate,fuel,codeTime]
  split <;> simp [machineEq]
theorem machineOptimal (F : Field) (n h : ℕ) (w : ℕ → ℕ) (z : Result n)
    (e : simulate F n h w (ticks n h) = some (some z)) :
    Valid F w h (design z) ∧ ∀ P, P ⊆ range n → robust F n h P → resultCost z ≤ price w P := by
  rw [exactCycles,if_pos le_rfl] at e
  exact fastSound (Option.some.inj e)
theorem machineNone (F : Field) (n h : ℕ) (w : ℕ → ℕ) :
    simulate F n h w (ticks n h) = some none ↔ ¬∃ P, P ⊆ range n ∧ robust F n h P := by
  rw [exactCycles,if_pos le_rfl,Option.some.injEq,fastNone]
theorem timeBound (n h : ℕ) :
    ticks n h ≤ 50 * (n+2)^13 * (min h (limit n) + 1) := by
  simp only [ticks,buildTicks,numMoves,rowCount,Bool.false_eq_true,if_false,if_true]
  ring_nf
  omega
#print axioms exactCycles
#print axioms machineOptimal
#print axioms machineNone
#print axioms timeBound
end Audit.PathPeriod.Profile.Windows.Threshold.Depth.Diagonal.Fast
