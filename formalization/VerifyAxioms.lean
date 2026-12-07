import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-!
# Standard-axiom check

`#check_dropformation_axioms` checks the transitive axiom dependencies of
each named theorem. The command accepts one or more comma-separated names.
-/

open Lean Elab Command

private def standardAxioms : Array Name :=
  #[``propext, ``Classical.choice, ``Quot.sound]

private def checkStandardAxioms (name : Name) : CommandElabM Unit := do
  let unexpected := (← collectAxioms name).filter fun axiomName =>
    !standardAxioms.contains axiomName
  unless unexpected.isEmpty do
    throwError "'{name}' depends on unapproved axioms: {unexpected.toList}"

syntax "#check_dropformation_axioms " ident,+ : command

elab_rules : command
  | `(#check_dropformation_axioms $names:ident,*) => do
      for name in names.getElems do
        let declaration ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo name
        match (← getEnv).find? declaration with
        | some (.thmInfo _) => pure ()
        | _ => throwErrorAt name "'{declaration}' is not a theorem"
        withRef name <| checkStandardAxioms declaration

elab "#check_dropformation_namespace " root:ident : command => do
  let namespaceName := root.getId
  let mut checked : Nat := 0
  for (name, _) in (← getEnv).constants.toList do
    if namespaceName.isPrefixOf (privateToUserName name) then
      withRef root <| checkStandardAxioms name
      checked := checked + 1
  if checked == 0 then
    throwErrorAt root "no declarations found in '{namespaceName}'"
  logInfo m!"Checked {checked} declarations in '{namespaceName}'"

/-- Check every declaration originating in a project module, including private
declarations and declarations with names outside the project's namespace. -/
elab "#check_dropformation_modules " root:ident " count " expected:num : command => do
  let env ← getEnv
  let moduleNames := env.allImportedModuleNames
  let imports := (moduleNames.filter (root.getId.isPrefixOf ·)).size
  unless imports == expected.getNat do
    throwErrorAt root "expected {expected.getNat} modules, imported {imports}"
  let mut checked : Nat := 0
  for (name, declaration) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      let origin := moduleNames[idx.toNat]!
      if root.getId.isPrefixOf origin then
        if declaration.isAxiom || declaration.isUnsafe then
          throwErrorAt root "'{name}' in '{origin}' is an axiom or unsafe declaration"
        withRef root <| checkStandardAxioms name
        checked := checked + 1
  if checked == 0 then
    throwErrorAt root "no declarations found in modules under '{root.getId}'"
  logInfo m!"Checked {checked} declarations from {imports} '{root.getId}' modules"
