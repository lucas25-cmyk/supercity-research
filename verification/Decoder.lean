import Tape
namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth.Diagonal.Fast
open Finset
set_option maxHeartbeats 2400000
variable {n d : ℕ} {F : Field} {w : ℕ → ℕ} {R : Rect n} {E : Pair n} {P : Mask} {s : Sig n}

open Tape

def pairT (n : ℕ) := prodT (digitT n) (digitT n)
def signT (n : ℕ) := prodT (digitT n) (pairT n)
def scopeT (n : ℕ) (mini : Bool) :=
  prodT (prodT (pairT n) (pairT n)) (if mini then one (zeroEdge n) else pairT n)
def seedT (n : ℕ) (mini : Bool) := prodT (scopeT n mini) (signT n)
def sigT (n : ℕ) (mini : Bool) := if mini then one (Z n) else signT n
def moveT (n : ℕ) (mini : Bool) : Tape (Combine n) :=
  prodT (scopeT n mini)
    (prodT (prodT (cat (one false) (one true)) (digitT n)) (prodT (sigT n mini) (sigT n mini)))
theorem pairOK (n : ℕ) : Models (pairT n) (pairs n) :=
  (digitOK n).prodOK (digitOK n)
theorem signOK (n : ℕ) : Models (signT n) (signs n) :=
  (digitOK n).prodOK (pairOK n)
theorem scopeOK (n : ℕ) (mini : Bool) : Models (scopeT n mini) (scopes n mini) := by
  cases mini
  · exact ((pairOK n).prodOK (pairOK n)).prodOK (pairOK n)
  exact ((pairOK n).prodOK (pairOK n)).prodOK (oneOK _)
theorem sigOK (n : ℕ) (mini : Bool) : Models (sigT n mini) (sigs n mini) := by
  cases mini
  · exact signOK n
  exact oneOK _
theorem moveOK (n : ℕ) (mini : Bool) : Models (moveT n mini) (moves n mini) :=
  (scopeOK n mini).prodOK (((oneOK false).catOK (oneOK true) |>.prodOK (digitOK n)).prodOK
    ((sigOK n mini).prodOK (sigOK n mini)))

def seedOpT (i : Seed n) : Tape (Op n) :=
  let key := addr (seedKey i)
  cat (mapT (checkOp i) (prodT (rangeT (n+1)) (rangeT (n+1))))
    (cat (one (.makeLeaf i.2 (decide (fits i.1.1 (little i.2.1)))))
      (cat (one (.compareCell key)) (one (.commitCell key))))
def moveOpT (i : Combine n) : Tape (Op n) :=
  cat (one (.readLeft (addr (loKey i)))) (cat (one (.readRight (addr (hiKey i))))
    (cat (one (.combine i.2.1)) (cat (one (.compareCell (addr (dest i)))) (one (.commitCell (addr (dest i)))))))
theorem seedOpOK (i : Seed n) : Models (seedOpT i) (seedCode i) :=
  (((rangeOK (n+1)).prodOK (rangeOK (n+1))).mapOK (checkOp i)).catOK
    ((oneOK _).catOK ((oneOK _).catOK (oneOK _)))
theorem moveOpOK (i : Combine n) : Models (moveOpT i) (moveCode i) :=
  (oneOK _).catOK ((oneOK _).catOK ((oneOK _).catOK ((oneOK _).catOK (oneOK _))))
def baseT (n : ℕ) (mini : Bool) : Tape (Op n) :=
  cat (cat (rep ((n+2)^9) .pushZero) (bindT (rev (seedT n mini)) ((n+1)^2+3) seedOpT)) (one .exchange)
def layerT (n : ℕ) (mini : Bool) : Tape (Op n) :=
  cat (cat (rep ((n+2)^9) .pushZero) (bindT (rev (moveT n mini)) 5 moveOpT)) (one .exchange)
theorem baseOK (n : ℕ) (mini : Bool) : Models (baseT n mini) (baseProgram n mini) := by
  have hh : Models (seedT n mini) (seeds n mini) := (scopeOK n mini).prodOK (signOK n)
  exact ((repOK _ _).catOK (hh.revOK.bindOK seedOpOK (fun i => (seedOpOK i).1.trans (seedTime i)))).catOK (oneOK _)
theorem layerOK (n : ℕ) (mini : Bool) : Models (layerT n mini) (layerProgram n mini) :=
  ((repOK _ _).catOK ((moveOK n mini).revOK.bindOK moveOpOK (fun i => (moveOpOK i).1))).catOK (oneOK _)

def buildT (n : ℕ) (mini : Bool) (d : ℕ) : Tape (Op n) :=
  let l := layerT n mini
  cat (baseT n mini) (bindT (rep d ()) l.len (fun _ => l))
theorem buildOK (n : ℕ) (mini : Bool) (d : ℕ) :
    Models (buildT n mini d) (compileBuild n mini d) := by
  have e : compileBuild n mini d =
      baseProgram n mini ++ (List.replicate d ()).flatMap (fun _ => layerProgram n mini) := by
    induction d with
    | zero => simp [compileBuild]
    | succ d ih => rw [compileBuild,ih,List.replicate_succ']; simp [List.flatMap_append]
  rw [e]
  exact (baseOK n mini).catOK ((repOK d ()).bindOK (fun _ => layerOK n mini) (fun _ => rfl))
def blockT (d : ℕ) (s : Sig n) : Tape (Op n) :=
  cat (cat (one (.focusCell (addr (top s)))) (buildT n true d)) (one (.compete (addr (top (Z n)))))
theorem blockOK (d : ℕ) (s : Sig n) : Models (blockT d s) (rootBlock d s) :=
  ((oneOK _).catOK (buildOK n true d)).catOK (oneOK _)
def decoder (n h : ℕ) : Tape (Op n) :=
  let d := min h (limit n)
  cat (cat (buildT n false d) (one .preserve))
    (bindT (rev (signT n)) (1+buildTicks n true d+1) (blockT d))
theorem decoderOK (n h : ℕ) : Models (decoder n h) (program n h) := by
  let d := min h (limit n)
  have e (s : Sig n) : (blockT d s).len = 1+buildTicks n true d+1 := by
    rw [(blockOK d s).1]
    simp only [rootBlock,List.length_append,List.length_cons,List.length_nil,buildTime]
  exact ((buildOK n false d).catOK (oneOK _)).catOK ((signOK n).revOK.bindOK (blockOK d) e)
#print axioms decoderOK
end Audit.PathPeriod.Profile.Windows.Threshold.Depth.Diagonal.Fast
