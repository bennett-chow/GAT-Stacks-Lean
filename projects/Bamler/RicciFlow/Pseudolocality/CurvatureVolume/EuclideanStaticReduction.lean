/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.CurvatureVolume.StaticCharts
import RicciFlow.Pseudolocality.CurvatureVolume.CompleteStaticReduction
import RicciFlow.Geometry.Comparison.Isoperimetry.ChartTransfer
import RicciFlow.Geometry.Comparison.Isoperimetry.Scaling
import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper
import DifferentialGeometry.Geometry.Metric.Distance.LocalBall

/-!
# The static curvature-volume bridge reduced to sharp Euclidean C1 isoperimetry

All geometric constants precede the manifold, metric and center. The modular
Euclidean premise is discharged in CurvatureVolume.Theorems by the independent
Geometry.Comparison.Isoperimetry.EuclideanC1 producer.
-/
set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open RicciFlow.Geometry.Comparison.Isoperimetry
open scoped Manifold ContDiff ENNReal
universe u
namespace RicciFlow.Pseudolocality
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- Sharp Euclidean C1 isoperimetry is sufficient for the entire static bridge.
Normal charts, ball coverage, compact domain closures, scalar lower bounds and
area-volume distortion are consequences, not supplied geometric hypotheses. -/
theorem complete_initial_geometry_bridge_of_euclidean_isoperimetry
    {n : ℕ} (hn : 2 ≤ n) (hEuclidean : EuclideanC1Isoperimetric n) :
    CompleteCurvatureVolumeInitialGeometryBridge.{u} n := by
  intro δ hδ hδ1
  obtain ⟨η, hη, hη1, hloss⟩ := exists_isoperimetric_chart_error n hδ hδ1
  let ρ := nearbyCurvatureVolumeChartRadius n η hη
  have hρ : 0 < ρ := (nearbyCurvatureVolumeChartRadius_bounds (by omega : 0 < n) hη).1
  let r := min (ρ / 4) (min (1 / ((n : ℝ) + 1)) (1 / 2))
  have hr : 0 < r := by dsimp [r]; positivity
  have hrρ : r ≤ ρ / 4 := min_le_left _ _
  have hrdim : r ≤ 1 / ((n : ℝ) + 1) := (min_le_right _ _).trans (min_le_left _ _)
  have hrhalf : r ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨r, hr, ?_⟩
  intro M _ _ _ _ _ _ g p hc hi q hq
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by simp only [finrank_euclideanSpace_fin]; omega⟩
  let G := scaleMetric 4 (by norm_num) g
  obtain ⟨Φ, hsource, htarget, _, hmetric⟩ :=
    normal_chart_at_nearby_center_of_initial_curvature_volume g hc p q hi hq hη hη1.le
  simp only [finrank_euclideanSpace_fin] at hsource htarget hmetric
  have hclosure : closure (riemannianBallOf g q r) ⊆ riemannianClosedBallOf g q r :=
    closure_minimal (fun x hx => show riemannianEDistOf g q x ≤ ENNReal.ofReal r from
      (show riemannianEDistOf g q x < ENNReal.ofReal r from hx).le)
      (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf g q r)
  have hcompact : IsCompact (closure (riemannianBallOf g q r)) :=
    (hc.closedEBall_isCompact q r).of_isClosed_subset isClosed_closure hclosure
  have htargetBall : riemannianBallOf G q ρ = riemannianBallOf g q (ρ / 2) := by
    have hh := riemannianBallOf_scaleMetric 4 (by norm_num) g q (ρ / 2)
    norm_num at hh
    simpa only [G, show (2 : ℝ) * (ρ / 2) = ρ by ring] using hh
  have hinside : closure (riemannianBallOf g q r) ⊆ Φ.target := by
    rw [htarget, htargetBall]
    intro x hx
    have hh := hclosure hx
    change riemannianEDistOf g q x < ENNReal.ofReal (ρ / 2)
    exact hh.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < ρ / 2)).mpr
      (lt_of_le_of_lt hrρ (by linarith)))
  have hisoG : AlmostEuclideanOn G δ (riemannianBallOf g q r) :=
    almostEuclideanOn_of_controlled_chart hEuclidean G Φ hη hη1
      (by simpa only [hsource] using hmetric) hloss hcompact hinside
  have hiso := (almostEuclideanOn_scaleMetric_iff g 4 (by norm_num) δ
    (riemannianBallOf g q r)).mp hisoG
  refine ⟨?_, hiso⟩
  refine initial_scalar_lower_of_unit_curvature g p q hr ?_ hrhalf hq ?_
  · simpa only [finrank_euclideanSpace_fin] using hrdim
  · simpa only [one_pow, div_one] using hi.1

/-- Closed specialization of the static bridge uses compactness-derived
completeness. The explicit theorem premise is Euclidean isoperimetry. -/
theorem closed_initial_geometry_bridge_of_euclidean_isoperimetry
    {n : ℕ} (hn : 2 ≤ n) (hEuclidean : EuclideanC1Isoperimetric n) :
    ClosedCurvatureVolumeInitialGeometryBridge.{u} n :=
  closed_initial_geometry_bridge_of_complete
    (complete_initial_geometry_bridge_of_euclidean_isoperimetry hn hEuclidean)

/-- Full closed target reduced to the sharp Euclidean inequality. This theorem
is conditional; Theorems supplies the unconditional headline. -/
theorem closed_curvature_volume_of_euclidean_isoperimetry
    {n : ℕ} (hn : 2 ≤ n) (hEuclidean : EuclideanC1Isoperimetric n) :
    ClosedCurvatureVolumePseudolocality.{u} n :=
  closed_curvature_volume_of_static_bridge hn
    (closed_initial_geometry_bridge_of_euclidean_isoperimetry hn hEuclidean)

/-- Full complete target with its universal constants independent of the global
curvature cap, reduced to the same explicit Euclidean theorem. -/
theorem complete_curvature_volume_of_euclidean_isoperimetry
    {n : ℕ} (hn : 2 ≤ n) (hEuclidean : EuclideanC1Isoperimetric n) :
    CompleteCurvatureVolumePseudolocality.{u} n :=
  complete_curvature_volume_of_static_bridge hn
    (complete_initial_geometry_bridge_of_euclidean_isoperimetry hn hEuclidean)

end RicciFlow.Pseudolocality
