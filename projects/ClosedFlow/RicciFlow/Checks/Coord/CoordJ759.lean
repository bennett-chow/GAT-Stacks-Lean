/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569DilationKernelSplit

/-! # Axiom check J759: Theorem 15.69 child (2b), kernel equivariance at regular base points

1. `#print axioms` of the public theorems of `Thm1569DilationKernelSplit.lean`.
2. Constant-closure scan (`#j759_scan`, the `#j742_scan` pattern) of the two glue theorems for
   the guarded name fragments of the J759 brief.
-/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.val_sliceDilation
#print axioms RicciFlow.Bamler.Structure.continuous_sliceDilation
#print axioms RicciFlow.Bamler.Structure.kernel_dilation_eq_of_eq
#print axioms RicciFlow.Bamler.Structure.kernel_dilation_eq_of_push
#print axioms RicciFlow.Bamler.Structure.thm1569DilationKernelRegular_of_push
#print axioms RicciFlow.Bamler.Structure.thm1569DilationPullback_apply
#print axioms RicciFlow.Bamler.Structure.limitRow_kernel_singularSlice_null
#print axioms RicciFlow.Bamler.Structure.thm1569DilationKernelPush_of_children
#print axioms RicciFlow.Bamler.Structure.thm1569DilationKernelRegular_of_children

open Lean Elab Command in
/-- Constant-closure scan for guarded name fragments, with the kind of each hit. -/
elab "#j759_scan " id:ident : command => do
  let env ← getEnv
  let has (s b : String) : Bool := (s.splitOn b).length > 1
  let frags : List String := ["NashRowOriginalRadius", "nashRowOriginalRadius",
    "Box216BridgeTransport", "box216BridgeTransport", "Thm1569TensorStatement",
    "pointedNashBasicProperties_on_interval", "Thm1569PoleNashConvergenceStatement",
    "Thm1569PoleTopSingularNullStatement", "CurvBall", "WeakBckwdsPseudo", "NashTransferCore",
    "hessTensorAt", "DevWA", "sorryAx"]
  let mut seen : NameSet := {}
  let mut stack : Array Name := #[id.getId]
  let mut hits : Array Name := #[]
  while h : stack.size > 0 do
    let n := stack.back
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    let s := n.toString
    if frags.any (has s ·) then hits := hits.push n
    if let some ci := env.find? n then
      for c in ci.getUsedConstantsAsSet do
        unless seen.contains c do stack := stack.push c
  let kinds := hits.map fun hn => match env.find? hn with
    | some (.thmInfo _) => s!"{hn} [theorem]"
    | some (.defnInfo _) => s!"{hn} [def]"
    | some (.axiomInfo _) => s!"{hn} [AXIOM]"
    | some _ => s!"{hn} [other]"
    | none => s!"{hn} [missing]"
  logInfo m!"{id.getId}: closure {seen.size}; fragment hits ({hits.size}): {kinds.toList}"

#j759_scan RicciFlow.Bamler.Structure.thm1569DilationKernelRegular_of_push
#j759_scan RicciFlow.Bamler.Structure.thm1569DilationKernelRegular_of_children
