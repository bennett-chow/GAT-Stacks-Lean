/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityWeakHeatFixedAdjoint
import RicciFlow.VolumeDichotomy.JointScalarOperators
import RicciFlow.VolumeDichotomy.TangentMovingVolumeContinuity
import RicciFlow.Geometry.Manifold.WithinParameterDerivative
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensityFamily

/-! # Compact support and joint continuity for the actual weak heat test coefficients -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
/-- Ordinary first time derivative of a globally smooth spacetime test. -/
theorem regularity_spacetime_test_time_derivative_contMDiff
    {φ : ℝ → M → ℝ} (hφ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (uncurry φ)) :
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (fun z : ℝ × M => deriv (fun t => φ t z.2) z.1) := by
  have hd := (hφ.contMDiffOn (s := (univ : Set ℝ) ×ˢ (univ : Set M))).derivWithin_fst
    (uniqueDiffOn_univ : UniqueDiffOn ℝ (univ : Set ℝ)) (m := ∞) (by simp)
  simpa only [uncurry_apply_pair, derivWithin_univ, univ_prod_univ, contMDiffOn_univ] using hd

/-- Spatial differentiation of the fixed-volume adjoint and time
differentiation do not enlarge the full spacetime support. -/
theorem regularity_heat_test_operators_zero_off_tsupport
    (q : SmoothRiemannianMetric 𝓘(ℝ, E) M) (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (φ : ℝ → M → ℝ) {t : ℝ} {x : M} (hx : (t, x) ∉ tsupport (uncurry φ)) :
    φ t x = 0 ∧ deriv (fun s => φ s x) t = 0 ∧
      regularityFixedVolumeAdjoint q (G t) (φ t) x = 0 := by
  have h := notMem_tsupport_iff_eventuallyEq.mp hx
  have ht : (fun s => φ s x) =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
    h.comp_tendsto (continuous_id.prodMk continuous_const).continuousAt
  have hs : (fun y => φ t y) =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
    h.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt
  have hr : (fun y => riemannianVolumeDensity (G t) q y*φ t y) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hs] with y hy
    rw [hy,mul_zero]
  have hl := (laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita (G t)) (G t) hr).1
  exact ⟨ht.self_of_nhds,ht.deriv_eq.trans (deriv_const t 0),by
    simp only [regularityFixedVolumeAdjoint,hl,mul_zero]⟩

/-- On an open smooth time slab both derivatives of the same test are
jointly continuous. The reference volume stays fixed in time. -/
theorem regularity_heat_test_operators_continuousOn
    (q : SmoothRiemannianMetric 𝓘(ℝ, E) M) (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {J : Set ℝ} (hJ : IsOpen J) (hG : LocallySmoothOn G J)
    {φ : ℝ → M → ℝ} (hφ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (uncurry φ)) :
    ContinuousOn (fun z : ℝ × M => deriv (fun t => φ t z.2) z.1) (J ×ˢ univ) ∧
    ContinuousOn (fun z : ℝ × M => regularityFixedVolumeAdjoint q (G z.1) (φ z.1) z.2)
      (J ×ˢ univ) := by
  have hφJ := hφ.contMDiffOn (s := J ×ˢ univ)
  have hρ := riemannianVolumeDensity_family_contMDiffOn q G hJ
    (chartGramMatrix_joint_contMDiffOn G J hG.contMDiffOn)
  have hρinv : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (fun z : ℝ × M => riemannianVolumeDensity (G z.1) q z.2) (J ×ˢ univ) := by
    apply (hρ.inv₀ (fun z _ => (riemannianVolumeDensity_pos q (G z.1) z.2).ne')).congr
    exact fun z _ => eq_inv_of_mul_eq_one_right (riemannianVolumeDensity_mul_swap q (G z.1) z.2)
  have hL := joint_scalar_operators_continuousOn G hJ.uniqueDiffOn hG.contMDiffOn
    (fun t x => riemannianVolumeDensity (G t) q x*φ t x) (hρinv.mul hφJ)
  exact ⟨(regularity_spacetime_test_time_derivative_contMDiff hφ).continuous.continuousOn,
    hρ.continuousOn.mul hL.fst⟩

end RicciFlow.VolumeDichotomy
