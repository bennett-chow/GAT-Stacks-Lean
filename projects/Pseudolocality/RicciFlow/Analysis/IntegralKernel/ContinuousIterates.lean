/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.IntegralKernel.FiniteResolvent
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Continuity of actual iterated kernels on a compact carrier

A continuous scalar kernel on a compact carrier has continuous genuine integral
iterates for any finite Borel measure. This is independent of the causal bounds
used later to establish convergence of the infinite correction series.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
namespace MeasureTheory
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Every actual left-recursive iterate of a continuous compact-carrier kernel
is jointly continuous in both endpoints. -/
theorem continuous_leftKernelIterate (μ : Measure X) [IsFiniteMeasure μ]
    (E : X → X → ℝ) (hE : Continuous (Function.uncurry E)) (n : ℕ) :
    Continuous (Function.uncurry (leftKernelIterate μ E n)) := by
  induction n with
  | zero => exact hE
  | succ n ih =>
    have hc : Continuous (fun p : (X × X) × X =>
        E p.1.1 p.2 * leftKernelIterate μ E n p.2 p.1.2) :=
      (hE.comp (continuous_fst.fst.prodMk continuous_snd)).mul
        (ih.comp (continuous_snd.prodMk continuous_fst.snd))
    rw [← continuousOn_univ]
    exact continuousOn_integral_of_compact_support isCompact_univ hc.continuousOn
      (fun _ y _ hy => (hy (mem_univ y)).elim)

end MeasureTheory
