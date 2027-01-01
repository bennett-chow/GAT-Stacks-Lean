import IndexTheory.Geometry.MetricRestrictionCoefficients
import DifferentialGeometry.Geometry.Metric.Euclidean

/-! # The actual rescaled metric on a fixed exterior open set -/
set_option autoImplicit false
noncomputable section
open Set TopologicalSpace Manifold DifferentialGeometry Filter
open scoped Manifold ContDiff Topology
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Rescale the original metric by `R⁻²` and pull it back by dilation, then
restrict to the fixed open set. The canonical flat fallback totalizes the
family at scales where dilation does not yet contain that set. -/
def rescaleMetricOnFixedOpen (U A : Opens E)
    (g : SmoothRiemannianMetric 𝓘(ℝ,E) U) (R : ℝ) :
    SmoothRiemannianMetric 𝓘(ℝ,E) A := by
  classical
  exact if h : 0 < R ∧ A ≤ (⟨(fun x : E => R • x) ⁻¹' U,
      U.isOpen.preimage (continuous_const.smul continuous_id)⟩ : Opens E)
    then (rescaleMetricOnOpen U g R h.1).restrictOpenOfSubset h.2
    else (euclideanMetric (E := E)).restrictOpen A

/-- Above the original exterior threshold, the fixed-domain family is exactly
restriction of the actual scaled pullback metric. -/
theorem rescaleMetricOnFixedOpen_eq
    (U A : Opens E) (g : SmoothRiemannianMetric 𝓘(ℝ,E) U)
    {a R R₀ : ℝ} (hR : 0 < R) (hA : ∀ x ∈ A, a ≤ ‖x‖)
    (hU : ∀ x : E, R₀ ≤ ‖x‖ → x ∈ U) (hthreshold : R₀ ≤ R*a) :
    rescaleMetricOnFixedOpen U A g R =
      (rescaleMetricOnOpen U g R hR).restrictOpenOfSubset
        (subset_rescaleMetricOnOpen_domain U A hR.le hA hU hthreshold) := by
  classical
  unfold rescaleMetricOnFixedOpen
  rw [dite_eq_left ⟨hR,subset_rescaleMetricOnOpen_domain U A hR.le hA hU hthreshold⟩]

/-- The threshold is explicit and applies simultaneously to every point in the
fixed open set; the original metric and dilation remain in the equality. -/
theorem eventually_rescaleMetricOnFixedOpen_inner
    (U A : Opens E) (g : SmoothRiemannianMetric 𝓘(ℝ,E) U)
    {a R₀ : ℝ} (ha : 0 < a) (hA : ∀ x ∈ A, a ≤ ‖x‖)
    (hU : ∀ x : E, R₀ ≤ ‖x‖ → x ∈ U) :
    ∀ᶠ R : ℝ in atTop, ∃ hR : 0 < R, ∃ hthreshold : R₀ ≤ R*a,
      ∀ (x : A) (v w : E),
        (rescaleMetricOnFixedOpen U A g R).inner x v w =
          g.inner ⟨R • (x : E),
            subset_rescaleMetricOnOpen_domain U A hR.le hA hU hthreshold x.property⟩ v w := by
  filter_upwards [eventually_ge_atTop (max 1 (R₀/a))] with R hR
  have hpos : 0 < R := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hR)
  have ht : R₀ ≤ R*a := (div_le_iff₀ ha).mp ((le_max_right _ _).trans hR)
  refine ⟨hpos,ht,?_⟩
  intro x v w
  rw [rescaleMetricOnFixedOpen_eq U A g hpos hA hU ht]
  exact rescaleMetricOnOpen_restrictSubset_inner U A g R hpos _ x v w

/-- The entire actual coefficient germ on the fixed open set is the original
coefficient field evaluated at the dilated point. -/
theorem metricCoefficientsOnFixedOpen_eventuallyEq_rescale
    (U A : Opens E) (g : SmoothRiemannianMetric 𝓘(ℝ,E) U)
    {a R R₀ : ℝ} (hR : 0 < R) (hA : ∀ x ∈ A, a ≤ ‖x‖)
    (hU : ∀ x : E, R₀ ≤ ‖x‖ → x ∈ U) (hthreshold : R₀ ≤ R*a) (x : A) :
    metricCoefficientsOnOpen A (rescaleMetricOnFixedOpen U A g R) =ᶠ[𝓝 (x : E)]
      fun y => metricCoefficientsOnOpen U g (R • y) := by
  rw [rescaleMetricOnFixedOpen_eq U A g hR hA hU hthreshold]
  exact (metricCoefficientsOnOpen_restrictSubset_eventuallyEq
    (rescaleMetricOnOpen U g R hR) _ x).trans
      (Eventually.of_forall fun y => metricCoefficientsOnOpen_rescale U g R hR y)

end IndexTheory
