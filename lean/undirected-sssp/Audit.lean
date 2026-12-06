import SSSP
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean Elab Command

/-- Check all declarations in the two public namespaces, including algorithm
definitions. The whitelist is the ordinary logical basis of the Lean libraries. -/
elab "#auditSSSP" : command => do
  let env ← getEnv
  let mut count : Nat := 0
  for (name, _) in env.constants.toList do
    if ((`UndirectedSSSP).isPrefixOf name || (`SSSP).isPrefixOf name) &&
        (name.toString.splitOn ".").all (fun segment => !segment.startsWith "_") then
      let ax ← collectAxioms name
      for a in ax do
        unless #[`propext, `Quot.sound, `Classical.choice].contains a do
          throwError "Unapproved axiom {a} in {name}"
      count := count + 1
  logInfo m!"Checked {count} public constants and their transitive dependencies."

#auditSSSP
