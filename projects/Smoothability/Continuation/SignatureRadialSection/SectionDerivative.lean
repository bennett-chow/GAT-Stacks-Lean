import Continuation.SignatureChartConnection.All
import Continuation.DiracAlongCurve.AlongCurve

/-! Original along-curve derivatives depend only on the germ and restrict the actual connection. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection AlongCurve CovariantDerivativeAlong
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace Variation
omit [FiniteDimensional ℝ E] in
theorem chartRepAt_eventuallyEq_of_eventuallyEq (γ : ℝ → M)
    {V W : ∀ t, TangentSpace I (γ t)} {t : ℝ}
    (h : ∀ᶠ s in 𝓝 t, V s = W s) :
    chartRepAt (I := I) γ V t =ᶠ[𝓝 t] chartRepAt (I := I) γ W t := by
  filter_upwards [h] with s hs
  rw [chartRepAt_apply, chartRepAt_apply, hs]

theorem covDerivAlong_congr_of_eventuallyEq (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    {V W : ∀ t, TangentSpace I (γ t)} {t : ℝ}
    (h : ∀ᶠ s in 𝓝 t, V s = W s) :
    covDerivAlong g γ V t = covDerivAlong g γ W t := by
  have hrep := chartRepAt_eventuallyEq_of_eventuallyEq (I := I) γ h
  rw [covDerivAlong_def, covDerivAlong_def, chartCovDerivAlong_def, chartCovDerivAlong_def]
  rw [hrep.deriv_eq, hrep.eq_of_nhds]
end Variation

namespace CovariantDerivativeAlong

theorem covDerivAlong_eq_leviCivita_of_eventuallyEq [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M) (t : ℝ)
    (hγ : ContMDiffAt 𝓘(ℝ) I 1 γ t)
    {X : ∀ x, TangentSpace I x} {V : ∀ s, TangentSpace I (γ s)}
    (hX : MDiffAt (T% X) (γ t))
    (hV : V =ᶠ[𝓝 t] (fun s => X (γ s))) :
    covDerivAlong g γ V t = (LeviCivita g).toFun X (γ t)
      (mfderiv 𝓘(ℝ) I γ t (1 : ℝ)) := by
  have hx : extChartAt I (γ t) (γ t) ∈ interior ((extChartAt I (γ t)).target : Set E) := by
    rw [(isOpen_extChartAt_target (γ t)).interior_eq]
    exact mem_extChartAt_target (γ t)
  rw [Variation.covDerivAlong_congr_of_eventuallyEq g γ hV,
    covDerivAlong_eq_native g γ (fun s => X (γ s)) t hx (hγ.mdifferentiableAt one_ne_zero),
    (LeviCivita g).derivAlongWithin_section
      (hγ.mdifferentiableAt one_ne_zero).mdifferentiableWithinAt hX, mfderivWithin_univ]
  rfl

end CovariantDerivativeAlong
end DifferentialGeometry.Geometry.Riemannian
