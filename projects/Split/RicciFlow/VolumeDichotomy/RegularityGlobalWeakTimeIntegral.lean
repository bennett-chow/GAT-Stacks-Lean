/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityWeakHeatAdjointTest
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Time integration for compact tests against a fixed reference volume -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A compact smooth spacetime function has zero integral of its time
derivative against the time-independent reference volume. -/
theorem regularity_integral_compact_time_derivative
    (q : SmoothRiemannianMetric 𝓘(ℝ, E) M) (φ : ℝ → M → ℝ)
    (hφ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (uncurry φ))
    (hc : HasCompactSupport (uncurry φ)) :
    let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M q
    (∫ z : ℝ × M, deriv (fun t => φ t z.2) z.1 ∂volume.prod μ) = 0 := by
  intro μ
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts q
  let : SigmaFinite μ := riemannianVolumeMeasure_sigmaFinite q
  let F := fun z : ℝ × M => deriv (fun t => φ t z.2) z.1
  have hs : Continuous F := (regularity_spacetime_test_time_derivative_contMDiff hφ).continuous
  have hFc : HasCompactSupport F := HasCompactSupport.intro hc fun z hz =>
    (regularity_heat_test_operators_zero_off_tsupport q (fun _ => q) φ hz).2.1
  rw [integral_prod_symm F (hs.integrable_of_hasCompactSupport hFc)]
  apply integral_eq_zero_of_ae
  apply Eventually.of_forall
  intro x
  let f := fun t => φ t x
  have hf : ContDiff ℝ ∞ f := (hφ.comp (contMDiff_id.prodMk contMDiff_const)).contDiff
  have hfc : HasCompactSupport f := by
    apply HasCompactSupport.intro (hc.image continuous_fst)
    intro t ht
    exact image_eq_zero_of_notMem_tsupport (f := uncurry φ) (x := (t, x))
      (fun h => ht ⟨(t, x), h, rfl⟩)
  exact integral_eq_zero_of_hasDerivAt_of_integrable
    (fun t => (hf.differentiable (by simp) t).hasDerivAt)
    ((hs.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport hfc.deriv)
    (hf.continuous.integrable_of_hasCompactSupport hfc)

end RicciFlow.VolumeDichotomy
