/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Comparison.BallCapture
import DifferentialGeometry.Geometry.Metric.Comparison.PartialDiffeomorphDistance

/-! # Two-sided distance comparison from genuine metric comparison on a compact ball -/
noncomputable section
open Bundle Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Manifold ContDiff ENNReal Topology
namespace RicciFlow.VolumeDichotomy
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]

/-- Compact-ball metric comparison controls both ambient distances. The lower
bound is proved by actual first-exit capture, so shortcuts outside the chart
are explicitly accounted for. -/
theorem worldline_distance_comparison_on_compact_ball
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (Φ : PartialDiffeomorph I J M N ∞) (p q : M) {R C : ℝ} (hC : 0 < C)
    (hcpt : IsCompact (riemannianClosedBallOf g p R))
    (hsource : riemannianClosedBallOf g p R ⊆ Φ.source)
    (hlower : ∀ z ∈ riemannianClosedBallOf g p R, ∀ v : TangentSpace I z,
      g.inner z v v ≤ C ^ 2 * h.inner (Φ z)
        (mfderiv I J (Φ : M → N) z v) (mfderiv I J (Φ : M → N) z v))
    (hupper : ∀ z ∈ riemannianClosedBallOf g p R, ∀ v : TangentSpace I z,
      h.inner (Φ z) (mfderiv I J (Φ : M → N) z v) (mfderiv I J (Φ : M → N) z v) ≤
        C ^ 2 * g.inner z v v)
    (hq : q ∈ riemannianBallOf g p R)
    (hmargin : C ^ 2 * (riemannianEDistOf g p q).toReal < R) :
    riemannianEDistOf h (Φ p) (Φ q) ≤ ENNReal.ofReal C * riemannianEDistOf g p q ∧
      riemannianEDistOf g p q ≤ ENNReal.ofReal C * riemannianEDistOf h (Φ p) (Φ q) := by
  let d₀ := riemannianEDistOf g p q
  let d₁ := riemannianEDistOf h (Φ p) (Φ q)
  have hR : 0 < R := (mul_nonneg (sq_nonneg C) ENNReal.toReal_nonneg).trans_lt hmargin
  have h₀ : d₀ ≠ ⊤ := ne_top_of_lt hq
  have hle := edistOf_map_le_of_metric_upper_on_ball g h Φ p q hR hC hsource hupper hq
  have hfinite : ENNReal.ofReal C * d₀ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top h₀
  have h₁ : d₁ ≠ ⊤ := ne_top_of_le_ne_top hfinite hle
  have hreal : d₁.toReal ≤ C * d₀.toReal := by
    have hh := ENNReal.toReal_mono hfinite hle
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le] using hh
  have hbuffer : C * d₁.toReal < R :=
    (mul_le_mul_of_nonneg_left hreal hC.le).trans_lt (by nlinarith [hmargin])
  have hmem : Φ q ∈ riemannianClosedBallOf h (Φ p) d₁.toReal := by
    change d₁ ≤ ENNReal.ofReal d₁.toReal
    rw [ENNReal.ofReal_toReal h₁]
  obtain ⟨_,hback⟩ := PartialDiffeomorph.symm_mem_riemannianClosedBall_of_metric_lower
    g h Φ p ENNReal.toReal_nonneg hC hbuffer hcpt hsource hlower (Φ q) hmem
  have hqsrc : q ∈ Φ.source :=
    hsource (show riemannianEDistOf g p q ≤ ENNReal.ofReal R from le_of_lt hq)
  have heq : Φ.symm.toPartialEquiv (Φ.toPartialEquiv q) = q := Φ.left_inv' hqsrc
  rw [heq] at hback
  refine ⟨hle, ?_⟩
  change d₀ ≤ ENNReal.ofReal (C*d₁.toReal) at hback
  simpa only [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_toReal h₁] using hback

end RicciFlow.VolumeDichotomy
