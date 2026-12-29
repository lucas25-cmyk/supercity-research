import Cycles
open Audit.PathPeriod.Profile.Windows.Threshold.Depth.Diagonal
open Audit.PathPeriod.Profile.Windows.Threshold.Depth.Diagonal.Fast
def main : IO Unit := do
  let w := fun _ => 7
  let k := ticks 1 0
  match simulate dark 1 0 w k with
  | some (some z) =>
    let a := design z
    unless a.cost == 7 && a.mask == {0} && reply a.positive 0 0 == (0,0) &&
        reply a.negativeTree 1 1 == (1,1) do throw (IO.userError "wrong optimum")
  | _ => throw (IO.userError "missing solution")
  unless (simulate dark 1 0 w (k-1)).isNone do throw (IO.userError "early halt")
  match simulate (fun _ _ => true) 1 0 w k with
  | some none => pure ()
  | _ => throw (IO.userError "wrong infeasibility result")
  IO.println s!"PASS one-site optimum and infeasibility at {k} instructions, timeout at {k-1}."
  let t := ticks 0 1
  match simulate dark 0 1 w t with
  | some (some z) =>
    unless z.hit.cost == 0 do throw (IO.userError "wrong base")
  | _ => throw (IO.userError "layer failed")
  IO.println s!"PASS both layer programs at {t} instructions."
