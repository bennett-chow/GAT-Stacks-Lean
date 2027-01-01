import Continuation.DiracNormalPhase.FramedLog

/-! # The same intrinsic radial curve in every retained frame chart

The original normal-domain logarithm determines the curve. The original moving
coframe and inverse normal chart give exactly that curve, at every real time.
-/

noncomputable section
open Bundle Set IndexTheory.Index
open scoped Manifold ContDiff Topology

namespace Smoothability.SpinSpinCCompatibility
local notation "E4" => EuclideanSpace ℝ (Fin 4)

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)

/-- The framed radial curve equals the intrinsic logarithmic radial curve as a whole
function. The radius, original exponential and retained inverse chart are unchanged. -/
theorem framed_radial_eq_log_radial :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ (a : M) (ρ : ℝ) (χ : OpenPartialHomeomorph (M × E4) (M × M)),
      χ.source = (c.cover a : Set M) ×ˢ Metric.ball 0 (8 * ρ) →
      (∀ p, χ p = (p.1, TauCeti.Manifold.riemannianExp I M p.1
        (((metricCoframe c a p.1).toContinuousLinearEquiv s.metric).symm p.2))) →
      (∀ p ∈ χ.target, (χ.symm p).1 = p.1) →
      ∀ p ∈ χ.target,
        TauCeti.Manifold.IsNormalDomain I M p.1 (Metric.ball 0 (8 * ρ)) →
        (fun t : ℝ => TauCeti.Manifold.riemannianExp I M p.1
          (((metricCoframe c a p.1).toContinuousLinearEquiv s.metric).symm
            (t • (χ.symm p).2))) =
        (fun t : ℝ => TauCeti.Manifold.riemannianExp I M p.1
          (t • TauCeti.Manifold.riemannianLog I M p.1 (Metric.ball 0 (8 * ρ)) p.2)) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro a ρ χ hs hf hb p hp hn
  funext t
  rw [riemannianLog_eq_framed_inverse c a ρ χ hs hf hb p hp hn, map_smul]

end Smoothability.SpinSpinCCompatibility
