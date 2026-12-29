import SmallCycles
namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth.Diagonal.Fast.Compact
open Finset
set_option maxHeartbeats 2400000
variable {n d : ℕ} {F : Field} {w : ℕ → ℕ} {R : Rect n} {c : Cut n} {P Q : Mask}
open Tape
def switches := cat (one false) (one true)
theorem switchOK : Models switches [false,true] := (oneOK false).catOK (oneOK true)
def flagT (n : ℕ) := prodT switches (digitT n)
theorem flagOK (n : ℕ) : Models (flagT n) (flags n) := switchOK.prodOK (digitOK n)
def scopeT (n : ℕ) (mini : Bool) :=
  prodT (prodT (pairT n) (pairT n)) (if mini then one (initial n true) else prodT (flagT n) (flagT n))
def seedT (n : ℕ) (mini : Bool) := prodT (scopeT n mini) (prodT switches (pairT n))
def moveT (n : ℕ) (mini : Bool) : Tape (Move n) :=
  prodT (scopeT n mini) (prodT (flagT n) (if mini then one (Z n) else signT n))
theorem scopeOK (n : ℕ) (mini : Bool) : Models (scopeT n mini) (scopes n mini) := by
  cases mini
  · exact ((pairOK n).prodOK (pairOK n)).prodOK ((flagOK n).prodOK (flagOK n))
  exact ((pairOK n).prodOK (pairOK n)).prodOK (oneOK _)
theorem moveOK (n : ℕ) (mini : Bool) : Models (moveT n mini) (moves n mini) := by
  cases mini
  · exact (scopeOK n false).prodOK ((flagOK n).prodOK (signOK n))
  exact (scopeOK n true).prodOK ((flagOK n).prodOK (oneOK _))
def seedOpT (i : Seed n) : Tape (Op n) :=
  let key := addr (seedKey i)
  cat (mapT (checkOp (oldSeed i)) (prodT (rangeT (n+1)) (rangeT (n+1))))
    (cat (one (.makeLeaf (token i) (decide (fits (oldSeed i).1.1 (little (oldSeed i).2.1) ∧ allowed i.1.2 (little (token i).1)))))
      (cat (one (.compareCell key)) (one (.commitCell key))))
def moveOpT (i : Move n) : Tape (Op n) :=
  cat (one (.readLeft (addr (loKey i)))) (cat (one (.readRight (addr (hiKey i))))
    (cat (one (.combine i.2.1)) (cat (one (.compareCell (addr (dest i)))) (one (.commitCell (addr (dest i)))))))
theorem seedOpOK (i : Seed n) : Models (seedOpT i) (seedCode i) :=
  (((rangeOK (n+1)).prodOK (rangeOK (n+1))).mapOK (checkOp (oldSeed i))).catOK
    ((oneOK _).catOK ((oneOK _).catOK (oneOK _)))
theorem moveOpOK (i : Move n) : Models (moveOpT i) (moveCode i) :=
  (oneOK _).catOK ((oneOK _).catOK ((oneOK _).catOK ((oneOK _).catOK (oneOK _))))
def baseT (n : ℕ) (mini : Bool) : Tape (Op n) :=
  cat (cat (rep (4*(n+2)^7) .pushZero) (bindT (rev (seedT n mini)) ((n+1)^2+3) seedOpT)) (one .exchange)
def layerT (n : ℕ) (mini : Bool) : Tape (Op n) :=
  cat (cat (rep (4*(n+2)^7) .pushZero) (bindT (rev (moveT n mini)) 5 moveOpT)) (one .exchange)
theorem baseOK (n : ℕ) (mini : Bool) : Models (baseT n mini) (baseProgram n mini) := by
  have hh : Models (seedT n mini) (seeds n mini) := (scopeOK n mini).prodOK (switchOK.prodOK (pairOK n))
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
def blockT (d : ℕ) (s : Ix n) : Tape (Op n) :=
  cat (cat (one (.focusCell (addr (pin s)))) (buildT n true d)) (one (.compete (addr (baseKey n))))
theorem blockOK (d : ℕ) (s : Ix n) : Models (blockT d s) (rootBlock d s) :=
  ((oneOK _).catOK (buildOK n true d)).catOK (oneOK _)
def decoder (n h : ℕ) : Tape (Op n) :=
  let d := min h (limit n)
  cat (cat (buildT n false d) (one .preserve))
    (bindT (rev (digitT n)) (1+buildTicks n true d+1) (blockT d))
theorem decoderOK (n h : ℕ) : Models (decoder n h) (program n h) := by
  let d := min h (limit n)
  have e (s : Ix n) : (blockT d s).len = 1+buildTicks n true d+1 := by
    rw [(blockOK d s).1]
    simp only [rootBlock,List.length_append,List.length_cons,List.length_nil,buildTime]
  exact ((buildOK n false d).catOK (oneOK _)).catOK ((digitOK n).revOK.bindOK (blockOK d) e)
#print axioms decoderOK
end Audit.PathPeriod.Profile.Windows.Threshold.Depth.Diagonal.Fast.Compact
