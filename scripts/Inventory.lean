import Lean
import FormalResolutions

/-! # Check dependencies of all constants in the collection, including private helpers -/

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for root in [`FormalResolutions, `MaximalVariation, `StiefelAugmentation, `SubspaceMeasurement,
      `DendriteTransience, `TamperedElephant, `SeriesPositivity] do
    let mut modules : Nat := 0
    let mut count : Nat := 0
    for i in [:env.header.moduleNames.size] do
      let name := env.header.moduleNames[i]!
      if root.isPrefixOf name then
        modules := modules + 1
        for c in env.header.moduleData[i]!.constNames do
          let deps ← liftCoreM (collectAxioms c)
          unless deps.all (allowed.contains ·) do
            throwError m!"Unexpected dependencies of {c} in {name}: {deps}"
          count := count + 1
    if modules == 0 then throwError m!"Missing module {root}"
    logInfo m!"{root} checked {count} constants in {modules} module(s)"
