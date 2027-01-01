/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.CanonicalInnerMetric

/-! # Actual scalar rescaling of the canonical inner metric comparisons -/
noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedFlowData.topology PointedFlowData.charted PointedFlowData.smooth
  PointedFlowData.sigmaCompact PointedFlowData.t2
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [SigmaCompactSpace M] [T2Space M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [ConnectedSpace M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [SigmaCompactSpace N] [T2Space N]
  [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}

namespace CandidateCanonicalLimitWitness
variable (W : CandidateCanonicalLimitWitness (N := N) g f hn o)

omit [CompleteSpace E] in
/-- The fixed old-time-minus-one gauge and outer scale recover exactly the
canonical shrinker at the scalar time s/q. -/
theorem recentered_scalar_metric_eq {q s : ℝ} (hq : 0 < q) (hs : s / q < 1) :
    scaleMetric (q / 2) (half_pos hq)
      (Diffeomorph.pullbackMetricCross
        (canonicalMetricFamily g f 1 hn.1 hn.2.1 (-1 + 2 * (s / q)))
        (canonicalFlowDiffeomorph g f 1 hn.1 hn.2.1
          (canonicalFlowParameter 1 (-1))).symm) =
      scaleMetric q hq (canonicalMetricFamily g f 1 hn.1 hn.2.1 (s / q)) := by
  rw [Diffeomorph.pullbackMetricCross_eq_pullbackMetric]
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  have he := congrArg (fun z : SmoothRiemannianMetric 𝓘(ℝ, E) M => z.inner x v w)
    (canonicalMetricFamily_recenter_minus_one g f hn.1 hn.2.1 hs)
  change (1 / 2 : ℝ) * _ = _ at he
  change (q / 2) * _ = q * _
  have heq := congrArg (fun r : ℝ => q * r) he
  convert heq using 1
  ring

/-- The actual doubly rescaled comparison metric, using the one old canonical
spatial gauge and the actual inner source extension. -/
def scalarMetricExtension (n j : ℕ) {q : ℝ} (hq : 0 < q) (s : ℝ) :
    SmoothRiemannianMetric 𝓘(ℝ, E) M :=
  scaleMetric (q / 2) (half_pos hq)
    (Diffeomorph.pullbackMetricCross (W.metricExtension n j (-1 + 2 * (s / q)))
      (canonicalFlowDiffeomorph g f 1 hn.1 hn.2.1
        (canonicalFlowParameter 1 (-1))).symm)

/-- Every fixed compact and every spatial derivative of the doubly rescaled
closed-source comparison converge uniformly on the requested scalar-time
window. The only geometric input is the original canonical witness. -/
theorem scalarMetricExtension_converges
    (n : ℕ) {q a b : ℝ} (hq : 0 < q)
    (hwin : Icc (-1 + 2 * (a / q)) (-1 + 2 * (b / q)) ⊆ (classicalSlab n).carrier)
    {K : Set M} (hK : IsCompact K) (p : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ s ∈ Icc a b,
      metricDerivNormSupOn K p (W.scalarMetricExtension n j hq s)
        (scaleMetric q hq (canonicalMetricFamily g f 1 hn.1 hn.2.1 (s / q)))
        (scaleMetric (q / 2) (half_pos hq) (Diffeomorph.pullbackMetricCross
          ((pointedCanonicalSlab g f hn o n).S.family.metric 0)
          (canonicalFlowDiffeomorph g f 1 hn.1 hn.2.1
            (canonicalFlowParameter 1 (-1))).symm)) < ε := by
  have hτ : MapsTo (fun s : ℝ => -1 + 2 * (s / q)) (Icc a b)
      (Icc (-1 + 2 * (a / q)) (-1 + 2 * (b / q))) := by
    intro s hs
    exact ⟨by linarith [div_le_div_of_nonneg_right hs.1 hq.le],
      by linarith [div_le_div_of_nonneg_right hs.2 hq.le]⟩
  obtain ⟨j₀, hj₀⟩ := metric_window_convergence_fixed_pullback_scale
    (W.metricExtension n) ((pointedCanonicalSlab g f hn o n).S.family.metric)
    ((pointedCanonicalSlab g f hn o n).S.family.metric 0)
    (fun K hK p ε hε => by
      obtain ⟨j₀, hj₀⟩ := W.metricExtension_converges n hK p hwin hε
      exact ⟨j₀, fun j hj => (hj₀ j hj).2⟩)
    (canonicalFlowDiffeomorph g f 1 hn.1 hn.2.1
      (canonicalFlowParameter 1 (-1))).symm (half_pos hq)
    (fun s => -1 + 2 * (s / q)) hτ hK p hε
  refine ⟨j₀, fun j hj s hs => ?_⟩
  have ht : s / q < 1 := by
    have htime := (hwin (hτ hs)).2
    change -1 + 2 * (s / q) ≤ 0 at htime
    linarith
  have hz := hj₀ j hj s hs
  have hcanon : (pointedCanonicalSlab g f hn o n).S.family.metric (-1 + 2 * (s / q)) =
      canonicalMetricFamily g f 1 hn.1 hn.2.1 (-1 + 2 * (s / q)) := rfl
  rw [hcanon, recentered_scalar_metric_eq (g := g) (f := f) (hn := hn) hq ht] at hz
  exact hz

end CandidateCanonicalLimitWitness
end RicciFlow.VolumeDichotomy
