import VerifyInterface
import Lean

/- Independent statement audit. Read fully elaborated types, not pretty-printed
strings. Inspect implicit arguments too. Reject a project constant even if it
is an abbreviation. Follow all references through types and available bodies. -/
open Lean

private def projectModule (m : Name) : Bool :=
  (`Six).isPrefixOf m || (`StanleyM3).isPrefixOf m || m == `VerifyInterface

private def standardModule (m : Name) : Bool :=
  (`Mathlib).isPrefixOf m || (`Init).isPrefixOf m || (`Lean).isPrefixOf m || (`Std).isPrefixOf m

private def refereeOrigin (env : Environment) (n : Name) : Elab.Command.CommandElabM Name := do
  let some i := env.getModuleIdxFor? n | throwError "No origin for {n}"
  return env.header.moduleNames[i]!

run_cmd do
  let env ← getEnv
  let mut names : NameSet := {}
  let mut direct : NameSet := {}
  let mut count : Nat := 0
  let mut queue : Array Name := #[]
  let mut bad : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if mod != `VerifyInterface then continue
    for ci in data.constants do
      unless ci.isTheorem && (`Referee).isPrefixOf ci.name do continue
      let mut localCount := 0
      for dep in ci.type.getUsedConstants do
        let m ← refereeOrigin env dep
        IO.println s!"REF\t{ci.name}\t{dep}\t{m}"
        if !(standardModule m) then
          bad := bad+1
          IO.println s!"NONSTANDARD\t{dep}\t{m}"
        direct := direct.insert dep
        queue := queue.push dep
        localCount := localCount+1
      IO.println s!"TYPE\t{ci.name}\t{localCount}\t{hash ci.type}"
      count := count+1
  let mut idx := 0
  let mut reached := 0
  while h : idx < queue.size do
    let dep := queue[idx]
    idx := idx+1
    if names.contains dep then continue
    names := names.insert dep
    reached := reached+1
    let m ← refereeOrigin env dep
    if projectModule m then
      IO.println s!"PROJECT\t{dep}\t{m}"
      bad := bad+1
    let some ci := env.find? dep | throwError "missing {dep}"
    for c in ci.type.getUsedConstants do
      unless names.contains c do queue := queue.push c
    if let some v := ci.value? true then
      for c in v.getUsedConstants do
        unless names.contains c do queue := queue.push c
  let mut nd := 0
  for n in direct do
    nd := nd+1
    IO.println s!"CONST\t{n}\t{← refereeOrigin env n}"
  if count == 0 || bad != 0 then throwError "Invalid type audit: {count} statements, {bad} problems"
  IO.println s!"PASS statements={count} direct={nd} recursive={reached} projectConstants={bad}"
