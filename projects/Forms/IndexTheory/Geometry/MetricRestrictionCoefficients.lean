import IndexTheory.Geometry.MetricCoefficientDecay
import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.OpenSubtype

/-! # Restricting the actual rescaled metric to a fixed annulus

The varying inverse-image metric domains contain a fixed open annulus at all
sufficiently large scales. Restricting to that annulus preserves the complete
coefficient germ, hence all ordinary derivatives there. No zero-extension
regularity across an annulus boundary is asserted.
-/
set_option autoImplicit false
noncomputable section
open Set TopologicalSpace Manifold DifferentialGeometry Filter
open scoped Manifold ContDiff Topology

namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- The exterior containment and the scale threshold produce the actual domain
inclusion needed to place every rescaled metric on one fixed open annulus. -/
theorem subset_rescaleMetricOnOpen_domain
    (U A : Opens E) {a R R₀ : ℝ} (hR : 0 ≤ R)
    (hA : ∀ x ∈ A, a ≤ ‖x‖) (hU : ∀ x : E, R₀ ≤ ‖x‖ → x ∈ U)
    (hthreshold : R₀ ≤ R * a) :
    A ≤ (⟨(fun x : E => R • x) ⁻¹' U,
      U.isOpen.preimage (continuous_const.smul continuous_id)⟩ : Opens E) := by
  intro x hx
  apply hU
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hR]
  exact hthreshold.trans (mul_le_mul_of_nonneg_left (hA x hx) hR)

/-- Restriction to a smaller open set preserves the actual bilinear coefficient
field on a neighborhood of every point of that smaller set. -/
theorem metricCoefficientsOnOpen_restrictSubset_eventuallyEq
    {U A : Opens E} (g : SmoothRiemannianMetric 𝓘(ℝ, E) U)
    (hA : A ≤ U) (x : A) :
    metricCoefficientsOnOpen A (g.restrictOpenOfSubset hA) =ᶠ[𝓝 (x : E)]
      metricCoefficientsOnOpen U g := by
  filter_upwards [A.isOpen.mem_nhds x.property] with y hy
  change metricCoefficientsOnOpen A (g.restrictOpenOfSubset hA) (⟨y,hy⟩ : A) =
    metricCoefficientsOnOpen U g (⟨y,hA hy⟩ : U)
  rw [metricCoefficientsOnOpen_apply, metricCoefficientsOnOpen_apply]
  rfl

/-- Every coefficient derivative at an interior point is preserved by the
actual metric restriction. The constant comparison form may be arbitrary. -/
theorem iteratedFDeriv_metricCoefficientsOnOpen_restrictSubset
    {U A : Opens E} (g : SmoothRiemannianMetric 𝓘(ℝ, E) U)
    (hA : A ≤ U) (x : A) (B : E →L[ℝ] E →L[ℝ] ℝ) (k : ℕ) :
    iteratedFDeriv ℝ k
      (fun y => metricCoefficientsOnOpen A (g.restrictOpenOfSubset hA) y - B) x =
    iteratedFDeriv ℝ k (fun y => metricCoefficientsOnOpen U g y - B) x := by
  exact ((metricCoefficientsOnOpen_restrictSubset_eventuallyEq g hA x).sub
    (Filter.EventuallyEq.refl _ _)).iteratedFDeriv ℝ k |>.eq_of_nhds

/-- The metric on the fixed annulus still evaluates the original metric at the
actual dilated point, retaining the original radial coordinate. -/
theorem rescaleMetricOnOpen_restrictSubset_inner
    (U A : Opens E) (g : SmoothRiemannianMetric 𝓘(ℝ, E) U)
    (R : ℝ) (hR : 0 < R)
    (hA : A ≤ (⟨(fun x : E => R • x) ⁻¹' U,
      U.isOpen.preimage (continuous_const.smul continuous_id)⟩ : Opens E))
    (x : A) (v w : E) :
    ((rescaleMetricOnOpen U g R hR).restrictOpenOfSubset hA).inner x v w =
      g.inner ⟨R • (x : E), hA x.property⟩ v w := by
  change (rescaleMetricOnOpen U g R hR).inner (Opens.inclusion hA x) v w = _
  exact rescaleMetricOnOpen_inner U g R hR _ v w

end IndexTheory
