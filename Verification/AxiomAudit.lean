import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! # Project axiom audit

`#audit_axioms decl₁ … declₙ` checks the axioms each named declaration depends on,
including dependencies through imported declarations. An unexpected axiom
produces an elaboration error at the corresponding declaration name.
-/

namespace FivePointEnergy.Verification

open Lean Elab Command

private def allowedAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

syntax (name := auditAxioms) "#audit_axioms" ident+ : command

@[command_elab auditAxioms]
def elabAuditAxioms : CommandElab
  | `(#audit_axioms $decls:ident*) => do
    let mut failed := false
    for decl in decls do
      let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo decl
      let axioms ← collectAxioms name
      let unexpected := axioms.filter fun axiomName => !allowedAxioms.contains axiomName
      unless unexpected.isEmpty do
        failed := true
        logErrorAt decl m!"'{name}' depends on axioms outside the project allowlist: {unexpected.toList}"
    unless failed do
      logInfo m!"Verified the axiom allowlist for {decls.size} declarations."
  | _ => throwUnsupportedSyntax

end FivePointEnergy.Verification

