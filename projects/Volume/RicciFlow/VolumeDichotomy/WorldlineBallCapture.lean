/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.WorldlineCompactExtension
import DifferentialGeometry.Geometry.Metric.Comparison.IntrinsicBallImage

/-! # First-exit capture and actual worldline endpoint continuation

The quadratic comparison is on a compact reference ball and is expressed using
the actual differential of an actual partial diffeomorphism. It produces the
compact lifts needed by the spacetime endpoint lemma.
-/
noncomputable section
open Bundle Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open scoped Manifold ContDiff ENNReal Topology
namespace RicciFlow.VolumeDichotomy

section Metric
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RegularSpace M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T3Space N]

/-- A bounded-distance point has a lift in the fixed compact reference ball,
by genuine metric comparison and first exit. -/
theorem worldline_ball_capture
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (Φ : PartialDiffeomorph I J M N ∞) (O : M) {D R C : ℝ}
    (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hcompact : IsCompact (riemannianClosedBallOf g O R))
    (hsub : riemannianClosedBallOf g O R ⊆ Φ.source)
    (hlower : ∀ z ∈ riemannianClosedBallOf g O R, ∀ v : TangentSpace I z,
      g.inner z v v ≤ C ^ 2 * h.inner (Φ z)
        (mfderiv I J (Φ : M → N) z v) (mfderiv I J (Φ : M → N) z v))
    (hmargin : C * (D + 1) + 1 < R) (q : N)
    (hbound : riemannianEDistOf h (Φ O) q ≤ ENNReal.ofReal D) :
    ∃ p ∈ riemannianClosedBallOf g O R, Φ p = q := by
  apply PartialDiffeomorph.riemannianBallOf_subset_image_of_metric_lower g h Φ hC
    hcompact hsub hlower (r := 1) (A := D + 1)
      (by
        change riemannianEDistOf g O O < ENNReal.ofReal 1
        rw [riemannianEDistOf_self, ENNReal.ofReal_one]
        exact zero_lt_one) hmargin
  exact hbound.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < D + 1)).mpr
    (by linarith))

end Metric

open RicciFlow.Geometry RicciFlow.Geometry.RicciFlowSpacetime

/-- Compact source lifts through the actual survival map yield endpoint
continuation. The preceding first-exit theorem constructs these lifts from
bounded distance and the genuine pullback quadratic comparison. -/
theorem worldline_continues_of_compact_lifts
    {I : Set ℝ} {X : Type*} [TopologicalSpace X] (S : RicciFlowSpacetime I X)
    (x : X) (u : ℕ → ℝ) (hu : ∀ n, u n ∈ S.survivalTimes x) {b : ℝ}
    (ht : Tendsto u atTop (𝓝 b)) (hb : b ∈ interior I)
    {K : Set (S.slice b)} (hK : IsCompact K) {J : Set ℝ} (hJ : IsCompact J)
    (hsurv : ∀ y ∈ K, ∀ s ∈ J, s ∈ S.survivalTimes y)
    (hwindow : ∀ᶠ n in atTop, u n ∈ J)
    (hlift : ∀ᶠ n in atTop, ∃ y ∈ K,
      S.survivalPoint y (u n) = S.survivalPoint x (u n)) :
    ∃ ε > 0, Ioo (b - ε) (b + ε) ⊆ S.survivalTimes x := by
  apply worldline_continues_past_compact_endpoint S x u hu ht hb
    (worldline_isCompact_tube S b hK hJ hsurv)
  apply Filter.Eventually.frequently
  filter_upwards [hwindow,hlift] with n hn hln
  obtain ⟨y,hy,he⟩ := hln
  exact ⟨(y,u n), ⟨hy,hn⟩, he⟩

end RicciFlow.VolumeDichotomy
