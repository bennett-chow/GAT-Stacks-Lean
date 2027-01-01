/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.HeatResidualEnergy
import RicciFlow.Analysis.Heat.Evolving.TimeDerivativeMoments
import RicciFlow.Analysis.Calculus.BackwardTimeSqrtWeight

/-! # The heat-residual first moment from the paper's weighted derivative budget -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The inverse-square-root derivative budget and Hessian budget produce
the small first moment of the ordinary heat residual. The bound depends
only on the maximal backward time, not on the test interval's length. -/
theorem heat_residual_abs_time_le_of_weighted_deriv
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b s d T L δ : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (hcarrier : Icc s d ⊆ J.carrier) (p : M) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ))
    (hL : T - s ≤ L)
    (hH : (∫ t in s..d, ∫ x, normSq0S (S.family.metric t) x 2
      (hessTensorAt (S.family.metric t) (u t) x)
      ∂conjugateKernelMeasure S.family.metric K T p t) ≤ δ)
    (hD : (∫ t in s..d, ∫ x, (Real.sqrt (T - t))⁻¹ * |deriv (fun r => u r x) t|
      ∂conjugateKernelMeasure S.family.metric K T p t) ≤ δ) :
    (∫ t in s..d, ∫ x,
      |deriv (fun r => u r x) t -
        laplacian (LeviCivita (S.family.metric t)) (S.family.metric t) (u t) x|
      ∂conjugateKernelMeasure S.family.metric K T p t) ≤
        Real.sqrt L * (δ + Real.sqrt ((Module.finrank ℝ E : ℝ) * δ)) := by
  let D := fun t => ∫ x, |deriv (fun r => u r x) t|
    ∂conjugateKernelMeasure S.family.metric K T p t
  have hDi : IntervalIntegrable D volume s d :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hsd).mpr
      (by simpa only [pow_one] using
        time_deriv_abs_pow_time_integrable hK hg has hsd hdT hTb p u hu 1)
  have hb := intervalIntegral.integral_le_sqrt_mul_inv_sqrt_weight hsd hdT hL hDi
    (fun _ _ => integral_nonneg (fun _ => abs_nonneg _))
  have hD' : (∫ t in s..d, D t) ≤ Real.sqrt L * δ := by
    apply hb.trans
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg L)
    simpa only [integral_const_mul] using hD
  have hh := (heat_residual_abs_time_integrable_and_le S hS hK hg has hsd hdT hTb
    hcarrier p u hu hH hD').2
  apply hh.trans
  have hlen : d - s ≤ L := (sub_le_sub_right hdT.le s).trans hL
  calc
    _ ≤ Real.sqrt L * δ + Real.sqrt L * Real.sqrt ((Module.finrank ℝ E : ℝ) * δ) :=
      add_le_add_right
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hlen) (Real.sqrt_nonneg _)) _
    _ = _ := by ring

end DifferentialGeometry.PDE.RicciFlow
