import Lean.Replay
import Lean.Util.Path
import Lean.Util.FoldConsts

/-!
Run after a successful Lake build. This is a separate kernel pass over the project's
compiled declarations, using the same Lean.Environment.replay operation as leanchecker.
Only the external imports are trusted. It does not import Parafree into the checking
environment. The most private .olean part supplies the body of each theorem.

The approach to reading the .olean parts follows the Lean 4.33.1 LeanChecker.lean
by Kim Morrison and Sebastian Ullrich, copyright 2023 Kim Morrison, Apache 2.0.
-/

open Lean

namespace ParafreeReplay

def parts (m : Name) : IO (ModuleData × ModuleData) := do
  let file ← findOLean m
  let mut files := #[file]
  for level in [OLeanLevel.server, OLeanLevel.private] do
    let part := level.adjustFileName file
    if ← part.pathExists then files := files.push part
  let modules ← readModuleDataParts files
  if h : 0 < modules.size then
    return (modules[0].1, modules[modules.size - 1].1)
  throw <| IO.userError s!"Cannot read {file}"

/-- Traverse proof bodies directly, including imported private declarations. -/
def checkDependencies (env : Environment) (decls : Std.HashMap Name ConstantInfo) : IO Unit := do
  let k := env.toKernelEnv
  let mut seen : Std.HashSet Name := {}
  let mut axioms : NameSet := {}
  let mut work := decls.toList.map Prod.fst
  while let c :: rest := work do
    work := rest
    if seen.contains c then continue
    seen := seen.insert c
    let some ci := k.find? c
      | throw <| IO.userError s!"Unresolved constant: {c}"
    if let .axiomInfo _ := ci then
      axioms := axioms.insert c
      unless [`propext, `Classical.choice, `Quot.sound].contains c do
        throw <| IO.userError s!"Unexpected axiom: {c}"
    for d in ci.getUsedConstantsAsSet do
      if !seen.contains d then work := d :: work
  IO.println s!"Checked {seen.size} reachable constants. Axioms: {axioms.toList}."

def verify (root : Name) : IO Unit := do
  let (main, _) ← parts root
  let localModules := main.imports.filter (fun i => root.isPrefixOf i.module)
  let mut deps : NameSet := {}
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut skipped := 0
  let mut count := 0
  for imp in localModules do
    let (api, body) ← parts imp.module
    for dep in api.imports do
      if !root.isPrefixOf dep.module then deps := deps.insert dep.module
    for ci in body.constants do
      if ci.isUnsafe || ci.isPartial then
        IO.println s!"Excluded runtime declaration: {ci.name}"
        skipped := skipped + 1
        continue
      if let .axiomInfo _ := ci then
        throw <| IO.userError s!"Axiom in project: {ci.name}"
      if ci.getUsedConstantsAsSet.contains `sorryAx then
        throw <| IO.userError s!"Sorry in project: {ci.name}"
      if let some prev := decls[ci.name]? then
        unless prev.type == ci.type do
          throw <| IO.userError s!"Duplicate with mismatched type: {ci.name}"
      else
        if let .thmInfo _ := ci then count := count + 1
        decls := decls.insert ci.name ci
  let packages : Array Import := deps.toList.toArray.map fun m => { module := m }
  IO.println s!"{localModules.size} project modules. {decls.size} declarations, {count} theorems."
  IO.println s!"{skipped} partial or unsafe entries outside the replay."
  IO.println s!"Loading {packages.size} direct external imports."
  let initial ← importModules packages {} 0
  let target := `Parafree.IsParafree.full_theorem
  unless decls.contains target do throw <| IO.userError "Missing theorem in project data."
  if (initial.toKernelEnv.find? target).isSome then
    throw <| IO.userError "Unexpected project import."
  IO.println "Replaying declarations in the Lean kernel."
  let result ← initial.replay decls
  -- The kernel stores the replayed constants in its second map, outside the
  -- import table and the asynchronous declarations used by Environment.contains.
  let some (.thmInfo info) := result.toKernelEnv.find? target
    | throw <| IO.userError "Final theorem missing."
  unless info.type == decls[target]!.type do throw <| IO.userError "Changed theorem type."
  checkDependencies result decls
  IO.println s!"Kernel replay succeeded, including {target}."

end ParafreeReplay

def main : IO Unit := do
  initSearchPath (← findSysroot)
  ParafreeReplay.verify `Parafree
