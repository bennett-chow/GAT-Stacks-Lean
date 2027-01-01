/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.CanonicalMovingBallMoment

/-! # Exact anchor-ball transport in the fixed pole gauge -/
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- A potential minimum is the same center in the normalized anchor metric. -/
theorem closedMovingBall_anchor_closed_ball
    (hn : normalizedGradientRicciSoliton g f) (p : M)
    (hp : IsMinOn (f : M → ℝ) univ p) (c : ℝ) (hc : 0 < c) (R : ℝ) :
    riemannianClosedBallOf (scalarCanonicalMetric hn (1-c)) p (Real.sqrt c * R) =
      (canonicalPoleDiffeomorph hn (1-c)) ⁻¹'
        riemannianClosedBallOf g p R := by
  let Φ := canonicalPoleDiffeomorph hn (1-c)
  have hm := scalarCanonicalMetric_rebase hn (a := 1-c) (b := 0) (by linarith)
    (by norm_num : (0 : ℝ) < 1)
  simp only [mul_zero, add_zero, scalarCanonicalMetric, canonicalMetricFamily_zero] at hm
  have he : 1-(1-c) = c := by ring
  simp only [he] at hm
  change scalarCanonicalMetric hn (1-c) =
    scaleMetric c hc (Diffeomorph.pullbackMetric g Φ) at hm
  rw [hm, riemannianClosedBallOf_scaleMetric]
  ext x
  change riemannianEDistOf (Diffeomorph.pullbackMetric g Φ) p x ≤ _ ↔
    riemannianEDistOf g p (Φ x) ≤ _
  rw [← Diffeomorph.pullbackMetricCross_eq_pullbackMetric,
    DifferentialGeometry.riemannianEDistOf_pullbackMetricCross]
  rw [show Φ p = p from canonicalPoleDiffeomorph_fixes_minimum hn p hp (1-c)]

end RicciFlow.VolumeDichotomy
