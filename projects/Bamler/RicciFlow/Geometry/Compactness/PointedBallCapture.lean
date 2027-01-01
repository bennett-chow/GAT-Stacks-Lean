/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Distance.CompactMargin
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.BallImage

/-! # The same pointed maps send fixed compact support into the prescribed ball -/
set_option autoImplicit false
noncomputable section
open Filter Set DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.Compactness
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : PointedRiemannianSeq.{u, uE, uH} I}
  {P : PointedRiemannianManifold.{u, uE, uH} I} {phi : ℕ → ℕ}
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

/-- The strict radial margin of a fixed compact subset is preserved eventually
by the original pointed convergence maps. No moving-ball indicator limit is used. -/
theorem eventually_image_compact_subset_same_ball
    (F : PointedRiemannianConvergenceMaps X P phi) (C : MetricConvergenceData F)
    (href : ∀ i, (C.domain i).referenceMetric = (C.domain i).limitMetric)
    (hcomplete : MetricComplete P) {K : Set P.M} (hK : IsCompact K)
    {rho : ℝ} (hrho : 0 < rho) (hKrho : K ⊆ riemannianBallOf P.metric P.basepoint rho) :
    ∀ᶠ i in atTop, K ⊆ F.source i ∧
      F.map i '' K ⊆ riemannianBallOf (X.obj (phi i)).metric (X.obj (phi i)).basepoint rho := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨r, hr, hrrho, hKr⟩ :=
    RicciFlow.Geometry.Metric.exists_pos_lt_ball_radius_of_isCompact
      P.metric P.basepoint hK hrho hKrho
  let L := (r + rho) / (2 * r)
  have hL : 1 < L := by dsimp [L]; apply (one_lt_div (by positivity)).mpr; linarith
  have hLr : L * r < rho := by
    dsimp [L]
    have heq : (r + rho) / (2 * r) * r = (r + rho) / 2 := by field_simp
    rw [heq]
    linarith
  have hKclosed : K ⊆ riemannianClosedBallOf P.metric P.basepoint r := by
    intro x hx
    change riemannianEDistOf P.metric P.basepoint x ≤ ENNReal.ofReal r
    exact le_of_lt (hKr hx)
  filter_upwards [F.eventually_image_closed_ball_subset C href hcomplete P.basepoint hr.le hL]
    with i hi
  refine ⟨hKclosed.trans hi.1, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hd := hi.2 ⟨x, hKclosed hx, rfl⟩
  have hb : F.map i P.basepoint = (X.obj (phi i)).basepoint := F.basepoint_map i
  rw [hb] at hd
  change riemannianEDistOf (X.obj (phi i)).metric
    (X.obj (phi i)).basepoint (F.map i x) < ENNReal.ofReal rho
  exact lt_of_le_of_lt hd ((ENNReal.ofReal_lt_ofReal_iff hrho).mpr hLr)

end RicciFlow.Geometry.Compactness
