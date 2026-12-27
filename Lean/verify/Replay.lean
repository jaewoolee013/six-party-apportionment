import Lean
import Lean.Replay
import Lean.Util.CollectAxioms

-- Verification only. Never imported by F07.
open Lean

def baseline : Array Import :=
  #[`Mathlib.Data.Real.Archimedean, `Mathlib.Algebra.Order.Floor.Ring,
    `Mathlib.Algebra.BigOperators.Fin, `Mathlib.Algebra.Order.BigOperators.Group.Finset,
    `Mathlib.Tactic.NormNum, `Mathlib.Tactic.Linarith, `Mathlib.Tactic.FinCases]

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let root := if args == ["negative"] then `F07.Bad else `F07
  let plain ← importModules baseline {} (trustLevel := 0)
  let project ← importModules #[{module := root}] {} (trustLevel := 0)
  let mut incoming : Std.HashMap Name ConstantInfo := {}
  let mut mods := 0
  let mut thms := 0
  let mut skipped := 0
  for m in project.header.moduleNames, data in project.header.moduleData do
    if (`F07).isPrefixOf m then
      mods := mods + 1
      IO.println s!"MODULE {m}"
      for ci in data.constants do
        if let .axiomInfo _ := ci then throw (IO.userError s!"FORBIDDEN_AXIOM {ci.name}")
        if ci.isUnsafe || ci.isPartial then
          skipped := skipped + 1
          IO.println s!"EXCLUDED {ci.name} unsafe={ci.isUnsafe} partial={ci.isPartial}"
          if let .thmInfo _ := ci then throw (IO.userError s!"skipped theorem {ci.name}")
        else
          if plain.contains ci.name || incoming.contains ci.name then
            throw (IO.userError s!"name conflict {ci.name}")
          if let .thmInfo _ := ci then thms := thms + 1
          incoming := incoming.insert ci.name ci
  IO.println s!"DECLARATIONS modules={mods} safeTotal={incoming.size} theoremInfo={thms} unsafeOrPartialSkipped={skipped}"
  if mods != 11 || thms == 0 || skipped != 0 then throw (IO.userError "unexpected scope")
  let goals := [`F07.triples_G,`F07.triples_HM,`F07.Six.weighted_gap,`F07.Six.finite_impossible,`F07.Six.extract,`F07.shortfall,`F07.fC07,`F07.fC07_house,`F07.impossibleHM,`F07.impossibleG,
    `F07.no_paths,`Apportion.no_table_G,`Apportion.no_table_HM,`Apportion.row_complete]
  for n in goals do
    if plain.contains n || !incoming.contains n then throw (IO.userError s!"missing theorem {n}")
  let checked ← Environment.replay incoming plain
  for (n, ci) in incoming.toList do
    let some actual := checked.find? n | throw (IO.userError s!"not replayed {n}")
    unless actual.type == ci.type do throw (IO.userError s!"type changed {n}")
    if let .thmInfo ti := ci then
      let .thmInfo ti' := actual | throw (IO.userError s!"not theorem {n}")
      unless ti.value == ti'.value do throw (IO.userError s!"term changed {n}")
  let (_, st) := ((incoming.toList.forM (fun (n,_) => CollectAxioms.collect n)).run checked).run {}
  for a in st.axioms do
    unless [`propext,`Classical.choice,`Quot.sound].contains a do
      throw (IO.userError s!"unexpected transitive axiom {a}")
  IO.println s!"SAFE_CLOSURE {st.axioms}"
  for n in goals do
    let some (.thmInfo _) := checked.find? n | throw (IO.userError s!"not theorem {n}")
    IO.println s!"RECHECKED {n}"
  let some (.thmInfo orig) := checked.find? `F07.impossibleHM | throw (IO.userError "missing")
  let valid := Declaration.thmDecl { orig with name := `Control }
  match checked.addDeclCore 0 valid (cancelTk? := none) with
  | .ok _ => IO.println "ORIGINAL_TERM_ACCEPTED"
  | .error _ => throw (IO.userError "valid control rejected")
  let wrong := Declaration.thmDecl { orig with name := `Control, value := mkConst `True.intro }
  match checked.addDeclCore 0 wrong (cancelTk? := none) with
  | .ok _ => throw (IO.userError "invalid proof accepted")
  | .error _ => IO.println "BAD_TERM_REJECTED"
  IO.println "KERNEL_REPLAY_OK"
