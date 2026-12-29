import SmallOptimal
namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth.Diagonal.Fast.Compact
open Finset
set_option maxHeartbeats 2400000
variable {n d : ℕ} {F : Field} {w : ℕ → ℕ} {R : Rect n} {c : Cut n} {P Q : Mask}
def seedCode (i : Seed n) : Code n :=
  (points n).map (checkOp (oldSeed i)) ++
    [.makeLeaf (token i) (decide (fits (oldSeed i).1.1 (little (oldSeed i).2.1) ∧ allowed i.1.2 (little (token i).1))),.compareCell (addr (seedKey i)),
     .commitCell (addr (seedKey i))]
def moveCode (i : Move n) : Code n :=
  [.readLeft (addr (loKey i)),.readRight (addr (hiKey i)),.combine i.2.1,
   .compareCell (addr (dest i)),.commitCell (addr (dest i))]
theorem seedExec (F : Field) (w : ℕ → ℕ) (f : Frame n) (m a : Mem n) (i : Seed n) :
    exec F w (quiet f m a) (seedCode i) = quiet f m (bid a (seed (data F f) w i)) := by
  rw [seedCode,catCode,show quiet f m a=flagState f m a true from rfl,checkAll]
  simp only [exec,List.foldl_cons,List.foldl_nil,tick,flagState,Bool.true_and,Bool.and_eq_true,
    decide_eq_true_eq,← and_assoc,gridExact]
  by_cases h : allowed i.1.2 (little (token i).1)
  · simp only [h,and_true,seed,if_true]
    rfl
  simp only [h,and_false,seed,if_false]
  rfl
theorem moveExec (F : Field) (w : ℕ → ℕ) (f : Frame n) (m a : Mem n) (i : Move n) :
    exec F w (quiet f m a) (moveCode i) = quiet f m (bid a (scatter m i)) := rfl
#print axioms seedExec
#print axioms moveExec
theorem batchOK {I : Type} (F : Field) (w : ℕ → ℕ) (f : Frame n) (m : Mem n)
    (emit : I → Code n) (offer : I → Bid n)
    (one : ∀ (a : Mem n) i, exec F w (quiet f m a) (emit i) = quiet f m (bid a (offer i)))
    (xs : List I) :
    exec F w (quiet f m (blank n)) (batch emit xs) = quiet f m (fill offer xs) := by
  induction xs with
  | nil => rfl
  | cons i l ih => rw [splitBatch,catCode,ih,one]; rfl
def baseProgram (n : ℕ) (mini : Bool) : Code n :=
  zeros n (4*(n+2)^7) ++ batch seedCode (seeds n mini) ++ [.exchange]
def layerProgram (n : ℕ) (mini : Bool) : Code n :=
  zeros n (4*(n+2)^7) ++ batch moveCode (moves n mini) ++ [.exchange]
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
def rootBlock (d : ℕ) (s : Ix n) : Code n :=
  [.focusCell (addr (pin s))] ++ compileBuild n true d ++ [.compete (addr (baseKey n))]
theorem rootBlockExec (F : Field) (w : ℕ → ℕ) (m : Mem n) (b : Option (Result n))
    (d : ℕ) (s : Ix n) :
    exec F w (waiting m b) (rootBlock d s) =
    waiting m (better resultCost (lookupDesign w d m s) b) := by
  rw [rootBlock,catCode,catCode,oneCode F w (waiting m b),tick,buildExec]
  rfl
theorem finishExec (F : Field) (w : ℕ → ℕ) (m : Mem n) (d : ℕ) (xs : List (Ix n)) :
    exec F w (waiting m none) (batch (rootBlock d) xs) =
    waiting m (scan resultCost (fun s => ⟨lookupDesign w d m s,0⟩) xs).out := by
  induction xs with
  | nil => rfl
  | cons s l ih => rw [splitBatch,catCode,ih,rootBlockExec]; rfl
def program (n h : ℕ) : Code n :=
  let d := min h (limit n)
  compileBuild n false d ++ [.preserve] ++ batch (rootBlock d) (digits n)
theorem machineEq (F : Field) (n h : ℕ) (w : ℕ → ℕ) :
    (exec F w (emptyState n) (program n h)).frame.incumbent = fast F n w h := by
  unfold program emptyState
  rw [catCode,catCode,buildExec,oneCode,tick]
  change (exec F w (waiting (dense (guardField n F) n w false (min h (limit n))) none) (batch (rootBlock (min h (limit n))) (digits n))).frame.incumbent = _
  rw [finishExec F w _ _ (digits n)]
  rfl
#print axioms buildExec
#print axioms machineEq
end Audit.PathPeriod.Profile.Windows.Threshold.Depth.Diagonal.Fast.Compact
