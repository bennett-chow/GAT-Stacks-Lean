import Continuation.SignatureRadialSection.All
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric

/-! Metric product rules for the original chart covariant derivative along curves. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Connection AlongCurve
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The original chart derivative is the actual metric moving-chart derivative. -/
theorem covDerivAlong_eq_alongCurve
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M) (V : ∀ t, TangentSpace I (γ t)) (t : ℝ)
    (hx : extChartAt I (γ t) (γ t) ∈ interior ((extChartAt I (γ t)).target : Set E)) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    covDerivAlong g γ V t = (CovariantDerivative.leviCivitaConnection I M).alongCurve γ V t := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  unfold covDerivAlong chartCovDerivAlong CovariantDerivative.alongCurve
    CovariantDerivative.alongCurveWithin CovariantDerivative.alongCurveInChartWithin
  rw [derivWithin_univ, derivWithin_univ, christoffelMap_LeviCivita_at_center g (γ t) hx]
  rfl

/-- The original chart covariant derivative satisfies the metric product rule. -/
theorem hasDerivAt_inner_covDerivAlong [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M} {V W : ∀ t, TangentSpace I (γ t)} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ) I γ t)
    (hV : DifferentiableAt ℝ (chartRepAt (I := I) γ V t) t)
    (hW : DifferentiableAt ℝ (chartRepAt (I := I) γ W t) t) :
    HasDerivAt (fun s => g.inner (γ s) (V s) (W s))
      (g.inner (γ t) (covDerivAlong g γ V t) (W t) +
        g.inner (γ t) (V t) (covDerivAlong g γ W t)) t := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hx : extChartAt I (γ t) (γ t) ∈ interior ((extChartAt I (γ t)).target : Set E) := by
    rw [(isOpen_extChartAt_target (γ t)).interior_eq]
    exact mem_extChartAt_target (γ t)
  have hm := CovariantDerivative.isMetricCompatible_leviCivitaConnection (M := M) I
  have h := hm.hasDerivAt_inner_alongCurve hγ hV hW
  change HasDerivAt (fun s => g.inner (γ s) (V s) (W s))
    (g.inner (γ t) ((CovariantDerivative.leviCivitaConnection I M).alongCurve γ V t) (W t) +
      g.inner (γ t) (V t) ((CovariantDerivative.leviCivitaConnection I M).alongCurve γ W t)) t at h
  rw [← covDerivAlong_eq_alongCurve g γ V t hx,
    ← covDerivAlong_eq_alongCurve g γ W t hx] at h
  exact h

end DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
