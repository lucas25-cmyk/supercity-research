import Machine
namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth.Diagonal.Fast
open Finset
set_option maxHeartbeats 2400000
variable {n d : ℕ} {F : Field} {w : ℕ → ℕ} {R : Rect n} {E : Pair n} {P : Mask} {s : Sig n}

def batch {I : Type} (emit : I → Code n) (xs : List I) := xs.reverse.flatMap emit
theorem splitBatch {I : Type} (emit : I → Code n) (xs : List I) (x : I) :
    batch emit (x::xs) = batch emit xs ++ emit x := by simp [batch,List.flatMap_append]
theorem batchOK {I : Type} (F : Field) (w : ℕ → ℕ) (f : Frame n) (m : Mem n)
    (emit : I → Code n) (offer : I → Bid n)
    (one : ∀ (a : Mem n) i, exec F w (quiet f m a) (emit i) = quiet f m (bid a (offer i)))
    (xs : List I) :
    exec F w (quiet f m (blank n)) (batch emit xs) = quiet f m (fill offer xs) := by
  induction xs with
  | nil => rfl
  | cons i l ih => rw [splitBatch,catCode,ih,one]; rfl
def zeros (n j : ℕ) : Code n := List.replicate j .pushZero
theorem zeroExec (F : Field) (w : ℕ → ℕ) (f : Frame n) (m : Mem n) (j : ℕ) :
    exec F w (quiet f m #[]) (zeros n j) = quiet f m (Array.replicate j none) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have t : zeros n (j+1) = zeros n j ++ [.pushZero] := by
      simp [zeros,List.replicate_succ']
    rw [t,catCode,ih,oneCode,Array.replicate_succ]
    rfl
def baseProgram (n : ℕ) (mini : Bool) : Code n :=
  zeros n ((n+2)^9) ++ batch seedCode (seeds n mini) ++ [.exchange]
def layerProgram (n : ℕ) (mini : Bool) : Code n :=
  zeros n ((n+2)^9) ++ batch moveCode (moves n mini) ++ [.exchange]
def compileBuild (n : ℕ) (mini : Bool) : ℕ → Code n
  | 0 => baseProgram n mini
  | d+1 => compileBuild n mini d ++ layerProgram n mini
theorem buildExec (F : Field) (w : ℕ → ℕ) (f : Frame n) (m : Mem n) (mini : Bool) (d : ℕ) :
    exec F w (quiet f m #[]) (compileBuild n mini d) =
    quiet f (dense (data F f) n w mini d) #[] := by
  induction d with
  | zero =>
    rw [compileBuild,baseProgram,catCode,catCode,zeroExec,← blank]
    rw [batchOK F w f m seedCode (seed (data F f) w) (seedExec F w f m),oneCode]
    rfl
  | succ d ih =>
    rw [compileBuild,catCode,ih,layerProgram,catCode,catCode,zeroExec,← blank]
    rw [batchOK F w f _ moveCode (scatter _) (moveExec F w f _),oneCode]
    rfl
def rootBlock (d : ℕ) (s : Sig n) : Code n :=
  [.focusCell (addr (top s))] ++ compileBuild n true d ++ [.compete (addr (top (Z n)))]
def waiting (m : Mem n) (b : Option (Result n)) := quiet ⟨m,none,b,true⟩ #[] #[]
theorem rootBlockExec (F : Field) (w : ℕ → ℕ) (m : Mem n) (b : Option (Result n))
    (d : ℕ) (s : Sig n) :
    exec F w (waiting m b) (rootBlock d s) =
    waiting m (better resultCost (lookupDesign w d m s) b) := by
  rw [rootBlock,catCode,catCode,oneCode F w (waiting m b),tick,buildExec]
  rfl
theorem finishExec (F : Field) (w : ℕ → ℕ) (m : Mem n) (d : ℕ) (xs : List (Sig n)) :
    exec F w (waiting m none) (batch (rootBlock d) xs) =
    waiting m (scan resultCost (fun s => ⟨lookupDesign w d m s,0⟩) xs).out := by
  induction xs with
  | nil => rfl
  | cons s l ih => rw [splitBatch,catCode,ih,rootBlockExec]; rfl
def program (n h : ℕ) : Code n :=
  let d := min h (limit n)
  compileBuild n false d ++ [.preserve] ++ batch (rootBlock d) (signs n)
theorem machineEq (F : Field) (n h : ℕ) (w : ℕ → ℕ) :
    (exec F w (emptyState n) (program n h)).frame.incumbent = fast F n w h := by
  unfold program emptyState
  rw [catCode,catCode,buildExec,oneCode,tick]
  change (exec F w (waiting (dense (guardField n F) n w false (min h (limit n))) none) (batch (rootBlock (min h (limit n))) (signs n))).frame.incumbent = _
  rw [finishExec F w _ _ (signs n)]
  rfl
#print axioms buildExec
#print axioms machineEq
end Audit.PathPeriod.Profile.Windows.Threshold.Depth.Diagonal.Fast
