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

def verify : IO Unit := do
  let mods : List Name := [
    `CoreProofs,
    `FurtherProofs,
    `LinkProofs,
    `Further,
    `Geometry,
    `Surgery,
    `CapsProof,
    `Models,
    `Spheres,
    `Longitudes,
    `Operations,
    `Boundaries,
    `Cocores,
    `CompactAmbient,
    `NoSplitting,
    `StandardBall,
    `CircleGroups,
    `Converse,
    `Parafree.LowerCentralLength,
    `Parafree.LinkApplications,
    `Parafree.MainResults]
  let localModules : Array Import := mods.toArray.map fun m => { module := m }
  let mut deps : NameSet := {}
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut skipped := 0
  let mut count := 0
  for imp in localModules do
    let (api, body) ← parts imp.module
    for dep in api.imports do
      if !mods.contains dep.module then deps := deps.insert dep.module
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
  let targets : List Name := [
    `Parafree.IsParafree.full_theorem,
    `Parafree.Pro.Homology.Revised.theoremA,
    `Parafree.Pro.theoremB,
    `Parafree.Pro.Homology.Revised.theoremE,
    `Parafree.Pro.Homology.Orr.Diagram.theoremF_i_algebra,
    `Parafree.Pro.Homology.Transport.theoremF_i_framed,
    `Parafree.Pro.Homology.Transport.SphereLink.theoremF_ii_group,
    `Parafree.Pro.Homology.Transport.Slicing.zero_group,
    `Parafree.Pro.Homology.Transport.Slicing.theoremF_ii_surgery,
    `Parafree.Pro.Homology.Transport.Slicing.theoremF_ii_compact,
    `Parafree.Pro.Homology.Transport.Slicing.Unknot.theoremF_ii_unknot,
    `Parafree.Pro.Homology.Revised.Vogel.theoremF_iii_aspherical,
    `Parafree.Adic.theoremC,
    `Parafree.Adic.Delta.theoremCii,
    `Parafree.Pro.Homology.Revised.theoremD,
    `Parafree.Pro.Homology.Revised.RibbonBlock.lemma93,
    `Parafree.Pro.Homology.Revised.Ribbon.theoremG_i_indecomposable,
    `Parafree.Pro.Homology.Orr.Diagram.theoremG_iii_obstruction,
    `Parafree.Pro.Homology.Transport.CircleLink.hbl_group,
    `Parafree.Pro.Homology.Transport.CircleLink.invariant,
    `Parafree.Pro.Homology.Transport.CircleLink.theoremF_i_geometric,
    `Parafree.Pro.Homology.Transport.CircleLink.theoremF_i_converse,
    `Parafree.Paper.theoremA,
    `Parafree.Paper.theoremB,
    `Parafree.Paper.theoremC,
    `Parafree.Paper.theoremD,
    `Parafree.Paper.theoremE,
    `Parafree.Paper.proposition91_group,
    `Parafree.Paper.proposition92,
    `Parafree.Paper.theoremF_i_converse,
    `Parafree.Paper.theoremG_ii_stages]
  for target in targets do
    unless decls.contains target do throw <| IO.userError s!"Missing target {target}"
    if (initial.toKernelEnv.find? target).isSome then
      throw <| IO.userError s!"Unexpected project import {target}"
  IO.println "Replaying all declarations in the Lean kernel."
  let result ← initial.replay decls
  for target in targets do
    let some (.thmInfo info) := result.toKernelEnv.find? target
      | throw <| IO.userError s!"Missing theorem {target}."
    unless info.type == decls[target]!.type do throw <| IO.userError s!"Changed theorem type {target}."
    IO.println s!"Theorem and type checked: {target}"
  checkDependencies result decls
  IO.println s!"Kernel replay succeeded, including {targets.length} named theorem checks."

end ParafreeReplay

def main : IO Unit := do
  initSearchPath (← findSysroot)
  ParafreeReplay.verify
