/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularLimitDimension
import RicciFlow.VolumeDichotomy.GoodSplitSliceFactor
import RicciFlow.VolumeDichotomy.WorldlineForwardSurvival

/-! # Four-dimensional regularity and forward continuation on the actual limit spacetime -/
noncomputable section
open Set Function MeasureTheory Bamler Bamler.MetricFlow DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology NNReal
namespace RicciFlow.VolumeDichotomy
universe u
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

/-- The given spacetime is the native regular part of the intrinsic metric flow.
Once every point is regular, completeness, connectedness, chart compatibility
and nonnegative Ricci imply actual forward survival to every later interior time. -/
theorem forward_survival_of_regular_intrinsic_limit
    {h : ℝ} (F : MetricFlow.{u} (Iio h))
    (hc : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    (hint : F.IsIntrinsic) (hne : ∀ t : Iio h, Nonempty (F.Slice t))
    (hreg : ∀ (t : Iio h) (y : F.Slice t), F.HasLocalDimension ⟨t,y⟩ 4)
    (hcone : ∀ (φ : F.RegularChart) (s : ℝ), s ∈ φ.openTimes → ∀ y : φ.Carrier,
      metricAlgebraicCurvatureTensorAt (φ.metric s) y ∈ algebraicCurvatureOperatorNonnegativeCone)
    {a b : ℝ} (ha : a < h) (hb : b < h) (hab : a ≤ b) (x : SliceManifold F a 4) :
    let hIn : (Iio h).Nontrivial :=
      ⟨h-1,by change h-1<h; linarith,h-2,by change h-2<h; linarith,by linarith⟩
    b ∈ (F.regularPartSpacetime ordConnected_Iio hIn hc).survivalTimes (x : F.regularPart) := by
  intro hIn
  have hslice (t : ℝ) (ht : t < h) :
      ConnectedSpace (SliceManifold F t 4) ∧ CompleteWorldlineSlice F ordConnected_Iio hIn t 4 := by
    obtain ⟨y⟩ := hne ⟨t,ht⟩
    let R := goodSliceRealization F ordConnected_Iio hIn ht 4 y (hreg _) (hint _)
    exact ⟨R.connectedSpace (hint _),R.riemannianMetricComplete⟩
  exact worldline_survives_forward_of_complete_connected_nonneg_ricci F ordConnected_Iio hIn hc 4 x
    (isOpen_Iio.interior_eq.ge ha) (isOpen_Iio.interior_eq.ge hb) hab
    (fun t ht => (hslice t (show t < h from (interior_subset (s := Iio h) ht))).1)
    (fun t ht => (hslice t (show t < h from (interior_subset (s := Iio h) ht))).2)
    (fun t _ => sliceMetric_ricci_nonneg_of_regular_charts F ordConnected_Iio hIn t 4
      (fun φ ht y v => ricciTensor_nonnegative_of_curvatureOperator_nonnegative _ _ 
        (hcone φ t ht y) v))

end RicciFlow.VolumeDichotomy
