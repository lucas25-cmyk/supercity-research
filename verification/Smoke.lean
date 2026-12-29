import Runtime
open Audit.PathPeriod.Profile.Windows.Threshold.Depth.Diagonal
def main : IO Unit := do
  let ans := optimize dark 1 (fun _ => 7) 0
  match ans.out with
  | none => throw (IO.userError "one-site solution missing")
  | some z =>
    if z.cost != 7 || z.mask != {0} || reply z.positive 0 0 != (0,0) ||
      reply z.negativeTree 1 1 != (1,1) || ans.work > total 1 4 then
      throw (IO.userError "invalid one-site result")
    IO.println s!"PASS one-site solution and both trees. Charge {ans.work}."
  let bad := optimize (fun _ _ => true) 1 (fun _ => 7) 0
  unless bad.out.isNone do throw (IO.userError "infeasible solution returned")
  IO.println "PASS one-site spurious-hit infeasibility."
