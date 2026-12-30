import VerifyInterface
import Lean

/- Standalone verification script. None of the library modules imports this file. -/
open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameMap (Name × ConstantInfo) := {}
  let mut refs : NameSet := {}
  let mut distinct := 0
  let mut differentTheorems := 0
  let mut count := 0
  let mut thms := 0
  let mut num := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`Six).isPrefixOf mod || (`StanleyM3).isPrefixOf mod || mod == `VerifyInterface then
      num := num+1
      IO.println s!"MODULE\t{mod}\t{data.constants.size}"
      for decl in data.constants do
        let name := decl.name
        if let some (prev,d) := seen.find? name then
          unless d.isTheorem && decl.isTheorem && d.type == decl.type &&
              d.value? true == decl.value? true do
            throwError "two different declarations named {name} in {prev} and {mod}"
          IO.println s!"REPEAT\t{name}\t{prev}\t{mod}\tsame type and proof"
        else
          distinct := distinct+1
          if decl.isTheorem then differentTheorems := differentTheorems+1
        seen := seen.insert name (mod,decl)
        for n in decl.type.getUsedConstants do refs := refs.insert n
        if let some v := decl.value? true then
          for n in v.getUsedConstants do refs := refs.insert n
        else if decl.isTheorem then throwError "no theorem body for {name}"
        if decl.isAxiom then throwError "local axiom: {name}"
        if (env.find? name).isNone then throwError "declaration not loaded: {name}"
        let axs ← collectAxioms name
        for a in axs do
          unless allowed.contains a do throwError "unexpected axiom {a} in {name}"
        count := count+1
        if decl.isTheorem then thms := thms+1
        IO.println s!"{if decl.isTheorem then "THM" else "DECL"}\t{mod}\t{name}\t{axs}"
  let mut direct := 0
  for n in refs do
    direct := direct+1
    if (env.find? n).isNone then throwError "missing dependency {n}"
    let axs ← collectAxioms n
    for a in axs do
      unless allowed.contains a do throwError "unexpected axiom {a} via {n}"
  IO.println s!"AUDIT distinctNames={distinct} distinctTheorems={differentTheorems} directDependencies={direct}"
  if thms == 0 then throwError "no theorems inspected"
  IO.println s!"PASS modules={num} declarations={count} theoremDeclarations={thms}"
