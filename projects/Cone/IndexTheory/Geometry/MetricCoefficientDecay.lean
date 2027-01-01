import IndexTheory.Analysis.DilationDecay
import IndexTheory.Geometry.MetricRescale

/-! # Coefficient decay of the actual rescaled exterior metric -/
set_option autoImplicit false
noncomputable section
open Set TopologicalSpace Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology

namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual Euclidean coefficient bilinear form of a metric on an open set,
extended by zero outside that set. Derivative estimates below are used only on
the open metric domain. -/
def metricCoefficientsOnOpen (U : Opens E)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) U) : E → E →L[ℝ] E →L[ℝ] ℝ :=
  Function.extend (Subtype.val : U → E) (fun x => g.inner x) 0

@[simp] theorem metricCoefficientsOnOpen_apply (U : Opens E)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) U) (x : U) :
    metricCoefficientsOnOpen U g x = g.inner x :=
  Subtype.val_injective.extend_apply _ _ x

theorem metricCoefficientsOnOpen_of_not_mem (U : Opens E)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) U) {x : E} (hx : x ∉ U) :
    metricCoefficientsOnOpen U g x = 0 := by
  apply Function.extend_apply'
  rintro ⟨y, rfl⟩
  exact hx y.property

variable [FiniteDimensional ℝ E]

/-- The zero extensions of the coefficient fields obey exactly the same
rescaling identity, because their open domains are actual inverse images. -/
theorem metricCoefficientsOnOpen_rescale (U : Opens E)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) U) (R : ℝ) (hR : 0 < R) (x : E) :
    metricCoefficientsOnOpen _ (rescaleMetricOnOpen U g R hR) x =
      metricCoefficientsOnOpen U g (R • x) := by
  classical
  let V : Opens E := ⟨(fun x : E => R • x) ⁻¹' U,
    U.isOpen.preimage (continuous_const.smul continuous_id)⟩
  by_cases hx : R • x ∈ U
  · have hxV : x ∈ V := hx
    change metricCoefficientsOnOpen V (rescaleMetricOnOpen U g R hR) (⟨x, hxV⟩ : V) =
      metricCoefficientsOnOpen U g (⟨R • x, hx⟩ : U)
    rw [metricCoefficientsOnOpen_apply, metricCoefficientsOnOpen_apply]
    ext v w
    exact rescaleMetricOnOpen_inner U g R hR ⟨x, hxV⟩ v w
  · have hxV : x ∉ V := hx
    rw [metricCoefficientsOnOpen_of_not_mem V _ hxV,
      metricCoefficientsOnOpen_of_not_mem U g hx]

/-- Finite-order exterior coefficient decay is inherited by the actual
rescaled metric, uniformly over the stated orders, scales and annular points. -/
theorem norm_rescaleMetricOnOpen_coefficients_le
    (U : Opens E) (g : SmoothRiemannianMetric 𝓘(ℝ, E) U)
    (B : E →L[ℝ] E →L[ℝ] ℝ) {C τ R₀ a R : ℝ}
    (hC : 0 ≤ C) (hτ : 0 ≤ τ) (ha : 0 < a) (ha1 : a ≤ 1)
    (hR : 0 < R) (hthreshold : R₀ ≤ R * a) (N : ℕ)
    (hdecay : ∀ k : ℕ, k ≤ N → ∀ y : E, R₀ ≤ ‖y‖ →
      ‖iteratedFDeriv ℝ k (fun z => metricCoefficientsOnOpen U g z - B) y‖ ≤
        C * ‖y‖ ^ (-τ - (k : ℝ))) :
    ∀ k : ℕ, k ≤ N → ∀ x : E, a ≤ ‖x‖ →
      ‖iteratedFDeriv ℝ k
        (fun z => metricCoefficientsOnOpen _ (rescaleMetricOnOpen U g R hR) z - B) x‖ ≤
      (C * a ^ (-τ - (N : ℝ))) * R ^ (-τ) := by
  have heq :
      (fun z => metricCoefficientsOnOpen _ (rescaleMetricOnOpen U g R hR) z - B) =
        fun z => metricCoefficientsOnOpen U g (R • z) - B := by
    funext z
    rw [metricCoefficientsOnOpen_rescale]
  rw [heq]
  exact norm_iteratedFDeriv_rescale_le_uniform
    (fun z => metricCoefficientsOnOpen U g z - B)
    hC hτ ha ha1 hR hthreshold N hdecay

end IndexTheory
