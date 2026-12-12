import Folkman271.Main

/-!
# Axiom audit

The main theorem and its three equivalent forms depend only on the three standard axioms of Lean and
Mathlib: `propext`, `Classical.choice` and `Quot.sound`.  In particular they use no `sorryAx`, no
`Lean.ofReduceBool` (the axiom behind `native_decide`) and no `Lean.trustCompiler`: every computation
in the proof was carried out by the kernel.

The command below fails the build if any other axiom appears.
-/

open Lean Elab Command in
/-- Fail unless the constant depends only on `propext`, `Classical.choice` and `Quot.sound`. -/
elab "#check_axioms_271 " id:ident : command => do
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let axs ← liftCoreM <| collectAxioms n
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for a in axs do
    unless allowed.contains a do
      throwError "{n} depends on the axiom {a}"
  logInfo m!"{n} depends only on the axioms {axs.toList}"

#check_axioms_271 fe334_le_271
#check_axioms_271 fe334_le_271_symm
#check_axioms_271 fe334_le_271_edgeSet
#check_axioms_271 fe334_le_271_sup

#print axioms fe334_le_271
