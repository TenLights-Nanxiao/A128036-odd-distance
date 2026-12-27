import Lean.Replay
import Lean.Util.Path

/- This file is a verification driver. No mathematical file imports it. -/
open Lean

abbrev Db := Std.HashMap Name ConstantInfo
abbrev Seen := Std.HashSet Name

/-- Transitive dependency check inside the submitted modules. -/
partial def reach (db : Db) (n : Name) (done : Seen) : Seen := Id.run do
  if done.contains n then return done
  let some ci := db[n]? | return done
  let mut ds := ci.type.getUsedConstants
  if let some v := ci.value? true then
    ds := ds ++ v.getUsedConstants
  return ds.foldl (fun ss d => reach db d ss) (done.insert n)

def verifyPath (db : Db) (root : Name) (required forbidden : List Name) : IO Unit := do
  let deps := reach db root {}
  unless deps.contains root do throw <| IO.userError s!"missing {root}"
  for needle in required do
    unless deps.contains needle do throw <| IO.userError s!"{root} did not use {needle}"
  for needle in forbidden do
    if deps.contains needle then throw <| IO.userError s!"{root} used {needle}"
  IO.println s!"Dependencies OK: {root} ({deps.size} local declarations, {required.length} required, {forbidden.length} excluded)."

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `Init}, {module := `Std}] {} (trustLevel := 0)
  let mut db : Db := {}
  let mut proofs := 0
  let mut skipped := 0
  for modName in ["A128036","Generate","Audit","PriorBridge","Perfect","Historical","Comparison","Extension"] do
    let (data, _) ← readModuleData (modName ++ ".olean")
    for ci in data.constants do
      if ci.isUnsafe || ci.isPartial then
        unless ci.name.toString.endsWith "._unsafe_rec" do
          throw <| IO.userError s!"unexpected runtime declaration: {ci.name}"
        skipped := skipped + 1
        continue
      if let .axiomInfo _ := ci then throw <| IO.userError s!"new axiom: {ci.name}"
      if let .thmInfo _ := ci then proofs := proofs + 1
      db := db.insert ci.name ci
  let checked ← Environment.replay db base
  for n in [`OddTernary.munoz, `OddTernary.optimal_output, `Audit.check, `Audit.question,
            `OddTernary.classification, `OddTernary.Pauli.full_size, `Priority.bridge, `Perfect.perfect_iff, `Perfect.buchanan,
            `Historical.historicalMaximum, `Historical.fourthClass,
            `Comparison.reduction, `Comparison.from_papers, `Comparison.recover_criterion,
            `Comparison.attained_with_old_data, `TernaryExtension.extension, `TernaryExtension.eight] do
    unless checked.contains n do throw <| IO.userError s!"not replayed: {n}"
  IO.println s!"Kernel replay OK: {db.size} local declarations ({proofs} theorems including auxiliaries), {skipped} runtime recursors omitted, no new axioms."
  let forbid := [`OddTernary.patch,`OddTernary.patchTail,`OddTernary.patch_ok,
    `OddTernary.grow, `OddTernary.start6,`OddTernary.start7,`OddTernary.start8,
    `OddTernary.start9,`OddTernary.start10,`OddTernary.start11,`OddTernary.start12,
    `OddTernary.start13,`OddTernary.lower_seed,`OddTernary.lower,`OddTernary.exact_maximum,
    `OddTernary.attained,`OddTernary.classification,`OddTernary.munoz,`Priority.strong_all,
    `Comparison.recover_criterion]
  let extra := [`Priority.HYC,`Priority.Buc,`Perfect.buchanan,`Comparison.reduction]
  verifyPath db `Historical.historicalMaximum
    [`OddTernary.splice,`Historical.patch_from_2019,`Historical.val6,`Historical.val7,
    `Historical.val8,`Historical.val9,`Historical.val11,`Historical.val12,
    `Priority.simplex_distance,`OddTernary.maximal] (forbid ++ extra)
  verifyPath db `Historical.fourthClass
    [`Historical.val7,`Historical.val11,`Historical.patch_from_2019,`OddTernary.splice]
    (forbid ++ extra ++ [`Historical.val6,`Historical.val8,`Historical.val12,`Priority.classical13])
  verifyPath db `Perfect.perfect_iff
    [`Perfect.incidence_odd,`Priority.bridge] (forbid ++ extra ++ [`OddTernary.splice])
  verifyPath db `Comparison.reduction
    [`Priority.HYC,`Perfect.buchanan,`Historical.val6]
    (forbid ++ [`OddTernary.splice,`Historical.historicalLower])
  verifyPath db `TernaryExtension.eight
    [`TernaryExtension.extension,`Historical.val9,`Historical.witnesses]
    (forbid ++ extra ++ [`OddTernary.splice,`Historical.patch_from_2019,`Historical.lift])
  IO.println "PASS"

