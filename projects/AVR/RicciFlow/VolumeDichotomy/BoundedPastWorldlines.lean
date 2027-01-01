/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SplitRegularSliceFactors
import RicciFlow.VolumeDichotomy.SelectedForwardScalar
import RicciFlow.VolumeDichotomy.RegularSliceCurvatureOperator
import RicciFlow.VolumeDichotomy.WorldlineGlobalCompleteness

/-! # Identifying complete ordinary slices over a scalar-bounded ancient time interval -/
noncomputable section
open Set Filter TopologicalSpace Bamler Bamler.MetricFlow DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Geometry RicciFlow.Geometry.RicciFlowSpacetime
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
universe u
variable {h : ℝ} {F : MetricFlow.{u} (Iio h)}
variable (hin : (Iio h).Nontrivial)
  (hc : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)

/-- On any interval of slice-wise scalar bounds, all worldlines between its
times exist in both directions. The constants may depend on the time, and no
scalar bound is required outside the interval. -/
theorem slice_survival_on_scalar_bounded_interval
    (hint : F.IsIntrinsic) (hne : ∀ t : Iio h, Nonempty (F.Slice t))
    (hall : ∀ t : Iio h, ∀ y : F.Slice t, F.HasLocalDimension ⟨t, y⟩ 4)
    (hcone : AmbientRegularCurvatureCone F)
    {C : ℝ} (hC : 0 ≤ C) (htime : ForwardFlowBoxScalarControl F ordConnected_Iio hin hc 4 C)
    {T : Set ℝ} (hT : T.OrdConnected) (hsub : T ⊆ Iio h)
    (hscalar : ∀ s ∈ T, ∃ K : ℝ, ∀ y : SliceManifold F s 4,
      metricScalarAt (SliceManifold.metric F s 4) y ≤ K)
    {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) (x : SliceManifold F a 4) :
    b ∈ (F.regularPartSpacetime ordConnected_Iio hin hc).survivalTimes (x : F.regularPart) := by
  rcases le_total a b with hab|hba
  · exact forward_survival_of_regular_intrinsic_limit F hc hint hne hall hcone
      (hsub ha) (hsub hb) hab x
  have hai := isOpen_Iio.interior_eq.ge (hsub ha)
  have hbi := isOpen_Iio.interior_eq.ge (hsub hb)
  have hgeom (s : ℝ) (hs : s ∈ interior (Iio h)) :
      ConnectedSpace (SliceManifold F s 4) ∧ CompleteWorldlineSlice F ordConnected_Iio hin s 4 := by
    have hs' := interior_subset hs
    obtain ⟨y⟩ := hne ⟨s,hs'⟩
    let R := goodSliceRealization F ordConnected_Iio hin hs' 4 y (hall _) (hint _)
    exact ⟨R.connectedSpace (hint _),R.riemannianMetricComplete⟩
  have hK (s : ℝ) (y : SliceManifold F s 4) :=
    sliceMetric_cone_of_regular_charts F ordConnected_Iio hin s 4 (fun φ ht => hcone φ s ht) y
  apply worldline_survives_backward_of_slice_scalar_bounds F ordConnected_Iio hin hc
    4 hbi hai hba hC (fun _ hs => (hgeom _ hs).1) (fun _ hs => (hgeom _ hs).2)
    (fun s _ y v => ricciTensor_nonnegative_of_curvatureOperator_nonnegative _ _ (hK s y) v)
    (fun s _ y => metricScalarAt_nonnegative_of_curvatureOperator_nonnegative _ _ (hK s y))
    _ (fun s hs => hscalar s (hT.out hb ha hs))
    (htime.continuous b a hbi hai hba) (htime.derivative b a hbi hai hba) x
  intro s _ y v
  let G := SliceManifold.metric F s 4
  let := SliceManifold.sigmaCompactSpace (F := F) (t := s) (n := 4) ordConnected_Iio hin
  rw [abs_of_nonneg (ricciTensor_nonnegative_of_curvatureOperator_nonnegative G y (hK s y) v)]
  have hu := metricRicciAt_le_half_scalar_mul_inner_of_curvatureOperator_nonnegative G y (hK s y) v
  rw [metricRicciAt_apply_eq_ricciTensor] at hu
  exact hu.trans (mul_le_mul_of_nonneg_right (by linarith
    [metricScalarAt_nonnegative_of_curvatureOperator_nonnegative G y (hK s y)])
    (metric_inner_self_nonneg G y v))

/-- The actual flow-box map on any two mutually surviving full slices is a
global diffeomorphism, and its metric is precisely the pulled-back target metric. -/
theorem exists_full_slice_diffeomorph_of_mutual_survival
    {a b : ℝ}
    (hab : ∀ z : SliceManifold F a 4,
      b ∈ (F.regularPartSpacetime ordConnected_Iio hin hc).survivalTimes (z : F.regularPart))
    (hba : ∀ z : SliceManifold F b 4,
      a ∈ (F.regularPartSpacetime ordConnected_Iio hin hc).survivalTimes (z : F.regularPart)) :
    let A : Opens (SliceManifold F a 4) := ⊤
    let S := F.regularPartSpacetime ordConnected_Iio hin hc
    ∃ e : A ≃ₘ⟮𝓡 4, 𝓡 4⟯ SliceManifold F b 4,
      (∀ z, (e z : F.regularPart) = S.survivalPoint ((z : SliceManifold F a 4) : F.regularPart) b) ∧
      Diffeomorph.pullbackMetricCross (SliceManifold.metric F b 4) e =
        SliceManifold.flowBoxMetric ordConnected_Iio hin hc A b := by
  intro A S
  let hr := fun z (_ : z ∈ A) => hab z
  let φ := SliceManifold.flowBoxMap ordConnected_Iio hin hc A b hr
  have hφ := SliceManifold.isLocalDiffeomorph_flowBoxMap ordConnected_Iio hin hc A b hr
  have hinj := SliceManifold.injective_flowBoxMap ordConnected_Iio hin hc A b hr
  have honto : Function.Surjective φ := by
    intro y
    obtain ⟨z,hz⟩ := SliceManifold.exists_survivalPoint_eq ordConnected_Iio hin hc y (hba y)
    refine ⟨⟨z,by trivial⟩,?_⟩
    apply SliceManifold.ext
    change S.survivalPoint (z : F.regularPart) b = (y : F.regularPart)
    have hy := S.time_mem_survivalTimes (y : F.regularPart)
    rw [show S.time (y : F.regularPart) = b from y.time_val] at hy
    rw [hz,worldline_survivalPoint_compose (hba y) hy]
    simpa only [show S.time (y : F.regularPart) = b from y.time_val] using
      S.survivalPoint_time (y : F.regularPart)
  let e := hφ.diffeomorphOfBijective ⟨hinj,honto⟩
  refine ⟨e,fun _ => rfl,?_⟩
  apply SmoothRiemannianMetric.ext_inner
  intro z v w
  rw [Diffeomorph.pullbackMetricCross_inner,
    SliceManifold.flowBoxMetric_eq ordConnected_Iio hin hc A b hr,localPullMetric_inner]
  rfl

end RicciFlow.VolumeDichotomy
