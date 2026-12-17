import Parafree
import Lean.Util.CollectAxioms

/-!
# Statements in the current paper and their axiom dependencies

Only partial or conditional conclusions are listed for F and G.
See docs/proof-map.md for how the hypotheses enter the geometric arguments.
-/

open Parafree.Paper

#check theoremA
#check corollaryA1
#check theoremB
#check corollaryB1
#check corollaryB2
#check theoremC
#check theoremC_ii
#check corollaryC1
#check theoremD
#check theoremE
#check corollaryE1
#check theoremF_i_algebra
#check theoremF_i_geometric
#print Parafree.Paper.ConcordantSublink
#check theoremF_i_converse
#check theoremF_i_of_realization
#check theoremF_ii_group
#check theoremF_ii_compact
#check theoremF_ii_surgery
#check theoremF_ii_unknot
#check theoremF_iii_aspherical
#check theoremG_i_indecomposable
#check theoremG_ii_surgery
#check theoremG_ii_stages
#check theoremG_iii_obstruction
#check proposition71
#check remark72
#check proposition91_group
#check proposition92
#check lemma93

open Lean in
run_cmd do
  let mut count : Nat := 0
  for (name, info) in (← getEnv).constants do
    unless (`Parafree.Paper).isPrefixOf name do continue
    if let .axiomInfo _ := info then
      throwError "Unexpected axiom in the paper namespace: {name}"
    let .thmInfo _ := info | continue
    count := count + 1
    for ax in ← collectAxioms name do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "{name} depends on an unexpected axiom: {ax}"
  if count == 0 then throwError "The paper namespace has no theorems"
  logInfo m!"Checked the dependencies of {count} paper theorems."
