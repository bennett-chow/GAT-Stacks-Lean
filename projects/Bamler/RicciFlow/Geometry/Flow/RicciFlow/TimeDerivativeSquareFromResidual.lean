/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.WithinDerivativeIntegral
import RicciFlow.Analysis.Heat.Evolving.MomentComparison
import RicciFlow.Analysis.Heat.Evolving.TimeDerivativeMoments
import RicciFlow.Geometry.Flow.RicciFlow.LaplacianEnergy

/-! # Time-derivative second moment from heat residual and Hessian energy -/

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

/-- The ordinary time-derivative square is controlled by the actual
heat-residual square and Hessian energy. This supplies the derivative
component of the large test budget in Bamler III `Cl_bounds_zi`. -/
theorem time_deriv_sq_integrable_and_le_of_heat_residual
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
    (hR : (∫ t in s..d, ∫ x, (deriv (fun r => u r x) t -
      laplacian (LeviCivita (S.family.metric t)) (S.family.metric t) (u t) x) ^ 2
      ∂conjugateKernelMeasure S.family.metric K T p t) ≤ A) :
    let F := fun t => ∫ x, (deriv (fun r => u r x) t) ^ 2
      ∂conjugateKernelMeasure S.family.metric K T p t
    IntegrableOn F (Icc s d) ∧
      (∫ t in s..d, F t) ≤ 2 * (A + (Module.finrank ℝ E : ℝ) * δ) := by
  have hi := time_deriv_abs_pow_time_integrable hK hg has hsd hdT hTb p u hu 2
  simp only [sq_abs] at hi
  refine ⟨hi, ?_⟩
  rcases hsd.eq_or_lt with rfl | hsd'
  · simp only [intervalIntegral.integral_same] at hR hH ⊢
    have hnδ := mul_nonneg (Nat.cast_nonneg (Module.finrank ℝ E)) hH
    linarith only [hR, hnδ]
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
  have hD2c : ContinuousOn (Function.uncurry (fun t x => (D t x) ^ 2))
      (Icc s d ×ˢ univ) := by
    change ContinuousOn (fun z : ℝ × M => (D z.1 z.2) ^ 2) (Icc s d ×ˢ univ)
    exact hDc.pow 2
  have hR2c : ContinuousOn (Function.uncurry (fun t x => (D t x - l t x) ^ 2))
      (Icc s d ×ˢ univ) := by
    change ContinuousOn (fun z : ℝ × M => (D z.1 z.2 - l z.1 z.2) ^ 2) (Icc s d ×ˢ univ)
    exact (hDc.sub hlc).pow 2
  have hL2c : ContinuousOn (Function.uncurry (fun t x => (l t x) ^ 2))
      (Icc s d ×ˢ univ) := by
    change ContinuousOn (fun z : ℝ × M => (l z.1 z.2) ^ 2) (Icc s d ×ˢ univ)
    exact hlc.pow 2
  have hb := moving_integral_le_const_mul_add hK hg has hsd hdT hTb p
    (fun t x => (D t x) ^ 2) (fun t x => (D t x - l t x) ^ 2) (fun t x => (l t x) ^ 2)
    hD2c
    hR2c
    hL2c 2 (fun t _ x => by
      simpa only [sub_add_cancel] using add_sq_le (a := D t x - l t x) (b := l t x))
  rw [intervalIntegral.integral_integral_derivWithin_Icc_eq hsd ν u (fun _ _ y => y ^ 2),
    intervalIntegral.integral_integral_derivWithin_Icc_eq hsd ν u
      (fun t x y => (y - l t x) ^ 2)] at hb
  have hLap := (laplacian_sq_time_integrable_and_le S hS hK hg has hsd hdT hTb
    hcarrier p u hu).2
  exact hb.trans (mul_le_mul_of_nonneg_left
    (add_le_add hR (hLap.trans (mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg _))))
    (by norm_num))

end DifferentialGeometry.PDE.RicciFlow
