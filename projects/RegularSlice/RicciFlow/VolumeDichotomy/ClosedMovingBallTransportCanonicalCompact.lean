/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedMovingBallTransportCompact

/-! # Compact canonical closed balls at every retained old time -/
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- Self-similarity carries the proper base metric's compact balls to compact
balls at every canonical time strictly before extinction. -/
theorem closedMovingBall_canonical_closed_ball_compact
    (hn : normalizedGradientRicciSoliton g f) [NeZero (Module.finrank ℝ E)]
    (p : M) (r : ℝ) {t : ℝ} (ht : t < 1) :
    IsCompact (riemannianClosedBallOf (scalarCanonicalMetric hn t) p r) := by
  let Φ := canonicalPoleDiffeomorph hn t
  have hm := scalarCanonicalMetric_rebase hn ht (by norm_num : (0 : ℝ) < 1)
  simp only [mul_zero, add_zero, scalarCanonicalMetric, canonicalMetricFamily_zero] at hm
  change canonicalMetricFamily g f 1 hn.1 hn.2.1 t =
    scaleMetric (1-t) (sub_pos.mpr ht) (Diffeomorph.pullbackMetric g Φ) at hm
  rw [show scalarCanonicalMetric hn t = _ from hm]
  let ρ := r / Real.sqrt (1-t)
  have hr : r = Real.sqrt (1-t) * ρ := by
    dsimp [ρ]
    field_simp [ne_of_gt (Real.sqrt_pos.mpr (sub_pos.mpr ht))]
  rw [hr, riemannianClosedBallOf_scaleMetric]
  have hset : riemannianClosedBallOf (Diffeomorph.pullbackMetric g Φ) p ρ =
      (Φ.symm : M → M) '' riemannianClosedBallOf g (Φ p) ρ := by
    ext y
    constructor
    · intro hy
      refine ⟨Φ y, ?_, Φ.symm_apply_apply y⟩
      change riemannianEDistOf g (Φ p) (Φ y) ≤ _
      change riemannianEDistOf (Diffeomorph.pullbackMetric g Φ) p y ≤ _ at hy
      rwa [← Diffeomorph.pullbackMetricCross_eq_pullbackMetric,
        DifferentialGeometry.riemannianEDistOf_pullbackMetricCross] at hy
    · rintro ⟨z, hz, rfl⟩
      change riemannianEDistOf (Diffeomorph.pullbackMetric g Φ) p (Φ.symm z) ≤ _
      rw [← Diffeomorph.pullbackMetricCross_eq_pullbackMetric,
        DifferentialGeometry.riemannianEDistOf_pullbackMetricCross, Φ.apply_symm_apply]
      exact hz
  rw [hset]
  exact (closedMovingBall_model_closed_ball_compact hn (Φ p) ρ).image Φ.symm.continuous

end RicciFlow.VolumeDichotomy
