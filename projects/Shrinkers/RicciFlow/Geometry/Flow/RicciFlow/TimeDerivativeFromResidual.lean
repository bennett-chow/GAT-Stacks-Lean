/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.WithinDerivativeIntegral
import RicciFlow.Analysis.Heat.Evolving.MomentComparison
import RicciFlow.Analysis.Heat.Evolving.TimeDerivativeMoments
import RicciFlow.Geometry.Flow.RicciFlow.LaplacianEnergy

/-! # Time-derivative control from heat residual and Hessian energy -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Operator
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The ordinary time derivative is controlled by the heat residual and
the actual Hessian energy. This supplies the intermediate step in Bamler III
`Cl_bounds_zi`, between the residual estimate and `eq_zi_desired_bound`. -/
theorem time_deriv_abs_integrable_and_le_of_heat_residual
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b s d T A δ : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (hcarrier : Icc s d ⊆ J.carrier) (p : M) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ))
    (hH : (∫ t in s..d, ∫ x, normSq0S (S.family.metric t) x 2
      (hessTensorAt (S.family.metric t) (u t) x)
      ∂conjugateKernelMeasure S.family.metric K T p t) ≤ δ)
    (hR : (∫ t in s..d, ∫ x, |deriv (fun r => u r x) t -
      laplacian (LeviCivita (S.family.metric t)) (S.family.metric t) (u t) x|
      ∂conjugateKernelMeasure S.family.metric K T p t) ≤ A) :
    let F := fun t => ∫ x, |deriv (fun r => u r x) t|
      ∂conjugateKernelMeasure S.family.metric K T p t
    IntegrableOn F (Icc s d) ∧
      (∫ t in s..d, F t) ≤ A +
        Real.sqrt (d - s) * Real.sqrt ((Module.finrank ℝ E : ℝ) * δ) := by
  have hi := time_deriv_abs_pow_time_integrable hK hg has hsd hdT hTb p u hu 1
  simp only [pow_one] at hi
  refine ⟨hi, ?_⟩
  rcases hsd.eq_or_lt with rfl | hsd'
  · simp only [intervalIntegral.integral_same] at hR
    simpa only [intervalIntegral.integral_same, sub_self, Real.sqrt_zero, zero_mul,
      add_zero] using hR
  let ν := fun t => conjugateKernelMeasure S.family.metric K T p t
  let D := fun t x => derivWithin (fun r => u r x) (Icc s d) t
  let l := fun t => laplacian (LeviCivita (S.family.metric t)) (S.family.metric t) (u t)
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hDc : ContinuousOn (Function.uncurry D) (Icc s d ×ˢ univ) :=
    (hu.derivWithin_fst (uniqueDiffOn_Icc hsd') (m := ∞) (by simp)).continuousOn
  have hlc : ContinuousOn (Function.uncurry l) (Icc s d ×ˢ univ) :=
    (contMDiffOn_laplacian_of_joint_metric_within_normed S.family.metric hmetric hu).continuousOn
  have hb := moving_integral_le_const_mul_add hK hg has hsd hdT hTb p
    (fun t x => |D t x|) (fun t x => |D t x - l t x|) (fun t x => |l t x|)
    hDc.abs (hDc.sub hlc).abs hlc.abs 1 (fun t _ x => by
      simpa only [one_mul, sub_add_cancel] using abs_add_le (D t x - l t x) (l t x))
  rw [intervalIntegral.integral_integral_derivWithin_Icc_eq hsd ν u (fun _ _ y => |y|),
    intervalIntegral.integral_integral_derivWithin_Icc_eq hsd ν u
      (fun t x y => |y - l t x|), one_mul] at hb
  have hLap := (abs_laplacian_time_integrable_and_le S hS hK hg has hsd hdT hTb
    hcarrier p u hu).2
  exact hb.trans (add_le_add hR (hLap.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg _)))
    (Real.sqrt_nonneg _))))

end DifferentialGeometry.PDE.RicciFlow
