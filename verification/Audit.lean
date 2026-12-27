module

import Lean
import Vacuum
import Solution

/-!
Read the kernel's axiom closure for every imported declaration originating in
the project. Use module indices, so declarations in open namespaces do not
disappear. Fail if the scan has no targets or if any forbidden axiom occurs.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules := env.header.moduleNames
  for m in modules do
    if (`Vacuum).isPrefixOf m || m == `Solution then IO.println s!"module\t{m}"
  let mut names : Array Name := #[]
  for (n, _) in env.constants do
    let some i := env.getModuleIdxFor? n | continue
    let m := modules[i.toNat]!
    if (`Vacuum).isPrefixOf m || m == `Solution then names := names.push n
  if names.isEmpty then throwError "No project declarations found"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut thms := 0
  for n in names.qsort Name.lt do
    let axs ← collectAxioms n
    for a in axs do
      unless allowed.contains a do throwError "{n} depends on forbidden axiom {a}"
    let some ci := env.find? n | throwError "Missing declaration {n}"
    let proof ← liftTermElabM (Meta.isProp ci.type)
    if proof then
      thms := thms + 1
    unless n.isInternal || isPrivateName n do
      let category := if proof then "theorem" else "declaration"
      let some i := env.getModuleIdxFor? n | throwError "Missing module for {n}"
      IO.println s!"{category}\t{n}\t{axs}\t{modules[i.toNat]!}"
  if thms == 0 then throwError "No project theorems found"
  IO.println s!"Checked {names.size} declarations, including {thms} proof constants"
