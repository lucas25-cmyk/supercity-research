import Lean
import Lean.Replay
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let src ← importModules #[{module := `ExactFour}] {} 0
  let base ← importModules (#[`Mathlib.Algebra.BigOperators.Ring.Finset,
    `Mathlib.Data.Finset.Max,`Mathlib.Data.Finset.Powerset,`Mathlib.Data.Finset.Prod,
    `Mathlib.Data.Finset.Sort,`Mathlib.Data.Fintype.BigOperators,`Mathlib.Data.Nat.Choose.Sum,
    `Mathlib.Tactic.Linarith,`Mathlib.Tactic.Ring.Basic].map fun x => {module:=x}) {} 0
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut modules := 0
  for mod in src.header.moduleNames, data in src.header.moduleData do
    if !base.header.moduleNames.contains mod then
      modules := modules+1
      IO.println s!"{mod} / {data.constants.size}"
      for c in data.constants do
        if !c.isUnsafe && !c.isPartial && !base.contains c.name then
          decls := decls.insert c.name c
  unless modules == 24 do throw (IO.userError "unexpected module count")
  let checked ← Lean.Environment.replay decls base
  let ns := "Audit.PathPeriod.Profile.Windows.Threshold.Depth.Advice."
  for k in ["fullSpectrum","rightSpectrum","switchSpectrum","exactRightPlus","exactBits4"] do
    let name := (ns ++ k).toName
    unless !base.contains name && checked.contains name do throw (IO.userError k)
    IO.println s!"Replayed {name}"
  IO.println s!"PASS kernel replay, {decls.size} declarations in {modules} modules"
