/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569KernelScaleRegularity

/-! # Axiom check J777: (K-scale) `thm1569NegKernelFlowScale` and (k-2) over (k-2-c0)

1. `#print axioms` of the public declarations of `Thm1569KernelScaleRegularity.lean`.
2. Constant-closure scan of the two node theorems for the guarded name fragments of the J777
   brief. Hits inside frozen statement Props (e.g. `hessTensorAt` in `Thm1569SolitonEq`) are
   expected.
-/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.eq_rpow_mul_of_potential_eq
#print axioms RicciFlow.Bamler.Structure.thm1569NegKernelFlowScale
#print axioms RicciFlow.Bamler.Structure.thm1569DilationModel_of_flowMap_kernel'
#print axioms RicciFlow.Bamler.Structure.norm_integral_kernel_le
#print axioms RicciFlow.Bamler.Structure.integrable_kernel
#print axioms RicciFlow.Bamler.Structure.kernelHeatFlowRestrict
#print axioms RicciFlow.Bamler.Structure.abs_thm1528KernelHeatFlow_le
#print axioms RicciFlow.Bamler.Structure.kernelHeatFlow_chart
#print axioms RicciFlow.Bamler.Structure.continuousAt_kernelHeatFlow_of_chart
#print axioms RicciFlow.Bamler.Structure.thm1569KernelHeatFlowRegular_of_initialContinuous

open Lean Elab Command in
/-- Constant-closure scan for guarded name fragments, with the kind of each hit. -/
elab "#j777_scan " id:ident : command => do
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

#j777_scan RicciFlow.Bamler.Structure.thm1569NegKernelFlowScale
#j777_scan RicciFlow.Bamler.Structure.thm1569KernelHeatFlowRegular_of_initialContinuous
