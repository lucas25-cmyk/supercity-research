import SmallCPU
open Audit.PathPeriod.Profile.Windows.Threshold.Depth.Diagonal
open Audit.PathPeriod.Profile.Windows.Threshold.Depth.Diagonal.Fast
def main : IO Unit := do
  let w := fun _ => 7
  let k := 2*Compact.ticks 1 0
  match Compact.solveCPU dark 1 0 w k with
  | some (some z) =>
    let a := design z
    unless a.cost == 7 && a.mask == {0} && reply a.positive 0 0 == (0,0) &&
        reply a.negativeTree 1 1 == (1,1) do throw (IO.userError "wrong optimum")
  | _ => throw (IO.userError "missing solution")
  unless (Compact.solveCPU dark 1 0 w (k-1)).isNone do throw (IO.userError "early halt")
  match Compact.solveCPU (fun _ _ => true) 1 0 w k with
  | some none => pure ()
  | _ => throw (IO.userError "wrong infeasibility result")
  IO.println s!"PASS compact one-site optimum and infeasibility at {k} cycles, timeout at {k-1}."
  let t := 2*Compact.ticks 0 1
  match Compact.solveCPU dark 0 1 w t with
  | some (some z) =>
    unless z.hit.cost == 0 do throw (IO.userError "wrong base")
  | _ => throw (IO.userError "layer failed")
  IO.println s!"PASS compact both layer programs at {t} cycles."
  let u := Compact.decoder 28 8
  let i := u.len-1
  match u.get i with
  | .compete _ => IO.println s!"PASS direct fetch of final instruction {i} (0-based), without expanding program."
  | _ => throw (IO.userError "bad final instruction")
  for (n,d) in [(14,6),(28,8),(56,10),(112,12)] do
    IO.println s!"Sites {n}, branch depth {d}, expanded schedules. Old {ticks n d}, new {Compact.ticks n d}."
