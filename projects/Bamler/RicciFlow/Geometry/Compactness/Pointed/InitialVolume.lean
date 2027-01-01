/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Volume

/-!
# Initial ball volume from canonical pointed metric convergence

All measures remain extended nonnegative measures. The lower bound comes
from the measured images of a compact limit ball and actual distance control.
-/

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set Filter MeasureTheory TopologicalSpace
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.CheegerGromovCompactness
open Integral.Measure
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle
private local instance (P : PointedRiemannianManifold.{u, uE, uH} I) :
    MeasurableSpace P.M := borel P.M
private local instance (P : PointedRiemannianManifold.{u, uE, uH} I) :
    BorelSpace P.M := ⟨rfl⟩
variable {X : PointedRiemannianSeq.{u, uE, uH} I}
  {P : PointedRiemannianManifold.{u, uE, uH} I} {phi : ℕ → ℕ}

/-- Volumes of actual images of a compact limit set converge. -/
theorem PointedRiemannianConvergenceMaps.tendsto_volume_image
    (Phi : PointedRiemannianConvergenceMaps X P phi)
    (C : MetricConvergenceData Phi)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData Phi i)
    {K : Set P.M} (hK : IsCompact K) :
    Tendsto (fun i => riemannianVolumeMeasure I (X.obj (phi i)).M (X.obj (phi i)).metric
      (Phi.map i '' K)) atTop (𝓝 (riemannianVolumeMeasure I P.M P.metric K)) := by
  have h := Phi.tendsto_setLIntegral_image C hcanonical hK
    (fun _ _ => (1 : ℝ≥0∞)) (fun _ => measurable_const)
    (f := fun _ => 1) (B := 1) (by simp)
    (Eventually.of_forall fun _ _ _ => le_rfl) (fun _ _ => tendsto_const_nhds)
  simpa only [lintegral_const, Measure.restrict_apply_univ, one_mul] using h

/-- A compact limit ball with a strict spatial buffer transfers any strictly
smaller volume lower bound to the actual ambient balls, eventually. -/
theorem PointedRiemannianConvergenceMaps.eventually_volume_ball_gt
    [NeZero (Module.finrank ℝ E)]
    (Phi : PointedRiemannianConvergenceMaps X P phi)
    (C : MetricConvergenceData Phi)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData Phi i)
    (hcomplete : MetricComplete P) {A R L : ℝ}
    (hA : 0 ≤ A) (hR : 0 < R) (hL : 1 < L) (hmargin : L * A < R)
    {V : ℝ≥0∞}
    (hV : V < riemannianVolumeMeasure I P.M P.metric
      (riemannianClosedBallOf P.metric P.basepoint A)) :
    ∀ᶠ i in atTop, V < riemannianVolumeMeasure I (X.obj (phi i)).M (X.obj (phi i)).metric
      (riemannianBallOf (X.obj (phi i)).metric (X.obj (phi i)).basepoint R) := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hc : RiemannianMetricComplete P.metric := ⟨MetricComplete.complete P hcomplete⟩
  let K := riemannianClosedBallOf P.metric P.basepoint A
  have hK : IsCompact K := hc.closedEBall_isCompact _ _
  have href : ∀ i, (C.domain i).referenceMetric = (C.domain i).limitMetric := by
    intro i
    rw [hcanonical]
    rfl
  have hvol := (Phi.tendsto_volume_image C hcanonical hK).eventually (Ioi_mem_nhds hV)
  have hball := Phi.eventually_image_closed_ball_subset C href hcomplete P.basepoint hA hL
  filter_upwards [hvol, hball] with i hi hbi
  apply hi.trans_le
  apply measure_mono
  intro x hx
  have hd := hbi.2 hx
  change riemannianEDistOf (X.obj (phi i)).metric (Phi.map i P.basepoint) x ≤
    ENNReal.ofReal (L * A) at hd
  rw [show Phi.map i P.basepoint = (X.obj (phi i)).basepoint from Phi.basepoint_map i] at hd
  exact hd.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hR).mpr hmargin)

end DifferentialGeometry.CheegerGromovCompactness
