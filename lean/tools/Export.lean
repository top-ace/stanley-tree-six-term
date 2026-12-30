import LeanExport.Basic
import Lean

/- Export all project declarations by kernel name, including private
and generated constants. LeanExport supplies the transitive closure. -/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `VerifyInterface}] {}
  let mut names : Array Name := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`Six).isPrefixOf mod || (`StanleyM3).isPrefixOf mod || mod == `VerifyInterface then
      for d in data.constants do
        names := names.push d.name
  if names.isEmpty then throw <| IO.userError "empty project export"
  LeanExport.dumpEnv env (some names.toList)
