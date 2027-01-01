/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.PositiveScalarSlab
import RicciFlow.VolumeDichotomy.CanonicalForwardBoxGeometry
import RicciFlow.VolumeDichotomy.FlowBoxCurvatureTransfer
import RicciFlow.VolumeDichotomy.WorldlineOrdinaryRecovery
import RicciFlow.VolumeDichotomy.WorldlineGlobalCompleteness
import RicciFlow.VolumeDichotomy.WorldlineMetricControl
import RicciFlow.VolumeDichotomy.WorldlineCompleteImage
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.RicciUpperBound

/-! # A bounded whole initial slice continues onto all sufficiently short future slices -/
noncomputable section
open Bundle Set Filter Bamler Bamler.MetricFlow DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Geometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
universe u

/-- The actual whole slice at zero has a uniform positive right interval on
which every transported slice is complete and onto and every full target slice
has the uniform scalar bound 2K. Future scalar bounds and backwards survival
are conclusions, not inputs. -/
theorem exists_positive_native_scalar_bound_and_surjective
    {h : ℝ} {F : MetricFlow.{u} (Iio h)} (hh : 0 < h)
    (hin : (Iio h).Nontrivial)
    (hc : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    (hall : ∀ t : Iio h, ∀ x : F.Slice t, F.HasLocalDimension ⟨t, x⟩ 4)
    (hint : F.IsIntrinsic) (hne : ∀ t : Iio h, Nonempty (F.Slice t))
    (hcone : AmbientRegularCurvatureCone F) {C K : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K)
    (htime : ForwardFlowBoxScalarControl F ordConnected_Iio hin hc 4 C)
    (hzero : ∀ y : SliceManifold F 0 4, metricScalarAt (SliceManifold.metric F 0 4) y ≤ K) :
    ∃ (ε : ℝ) (hε : 0 < ε) (hεh : ε < h),
      let hsurv := canonicalFullForwardBox_survival hin hc hall hint hne hcone hε.le hεh
      ∀ (r : ℝ) (hr : r ∈ Icc 0 ε),
        CompleteWorldlineFlowBox F ordConnected_Iio hin hc 0 4 r ∧
        (∀ y : SliceManifold F r 4, metricScalarAt (SliceManifold.metric F r 4) y ≤ 2 * K) ∧
        Function.Surjective (SliceManifold.flowBoxMap ordConnected_Iio hin hc ⊤ r
          (fun y _ => hsurv y hr)) := by
  obtain ⟨ε, hε, hεh, hshort⟩ := exists_pos_short_scalar_time hh hC hK
  refine ⟨ε, hε, hεh, ?_⟩
  intro hsurv
  let A : TopologicalSpace.Opens (SliceManifold F 0 4) := ⊤
  let G := SliceManifold.flowBoxMetric ordConnected_Iio hin hc A
  let _ := SliceManifold.sigmaCompactSpace (F := F) (t := 0) (n := 4) ordConnected_Iio hin
  let _ := SliceManifold.sigmaCompactSpace_opens ordConnected_Iio hin A
  let _ : ConnectedSpace (SliceManifold F 0 4) :=
    (nativeSlice_complete_connected hin hall hint hne ⟨0, hh⟩).2
  let _ : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))) := ⟨by simp⟩
  let φ (r : ℝ) (hr : r ∈ Icc 0 ε) :=
    SliceManifold.flowBoxMap ordConnected_Iio hin hc A r (fun y _ => hsurv y hr)
  have hscalar (r : ℝ) (hr : r ∈ Icc 0 ε) (x : A) :
      metricScalarAt (G r) x = metricScalarAt (SliceManifold.metric F r 4) (φ r hr x) :=
    (full_flowBox_curvature_at hin hc (fun y => hsurv y hr) x).1
  have hRG (r : ℝ) (hr : r ∈ Icc 0 ε) (x : A) :
      metricAlgebraicCurvatureTensorAt (G r) x ∈ algebraicCurvatureOperatorNonnegativeCone :=
    (full_flowBox_curvature_at hin hc (fun y => hsurv y hr) x).2.2.mpr
      (sliceMetric_cone_of_regular_charts F ordConnected_Iio hin r 4
        (fun ψ hs => hcone ψ r hs) _)
  have hnonneg (x : A) (r : ℝ) (hr : r ∈ Icc 0 ε) : 0 ≤ metricScalarAt (G r) x :=
    metricScalarAt_nonnegative_of_curvatureOperator_nonnegative (G r) x (hRG r hr x)
  have ha : 0 ∈ Icc 0 ε := left_mem_Icc.mpr hε.le
  have h0i : 0 ∈ interior (Iio h) := isOpen_Iio.interior_eq.ge hh
  have hεi : ε ∈ interior (Iio h) := isOpen_Iio.interior_eq.ge hεh
  have hstartBound (x : A) : metricScalarAt (G 0) x ≤ K := by
    have hφ : φ 0 ha x = x.val := SliceManifold.flowBoxMap_self ordConnected_Iio hin hc A _ x
    calc
      _ = metricScalarAt (SliceManifold.metric F 0 4) (φ 0 ha x) := hscalar 0 ha x
      _ = metricScalarAt (SliceManifold.metric F 0 4) x.val :=
        congrArg (metricScalarAt (SliceManifold.metric F 0 4)) hφ
      _ ≤ K := hzero x.val
  have hbound := scalar_worldlines_bounded_forward_of_initial_bound
    (fun (x : A) r => metricScalarAt (G r) x) hε.le hC hK hshort
    (htime.continuous 0 ε h0i hεi hε.le) hnonneg
    (htime.derivative 0 ε h0i hεi hε.le) hstartBound
  have hflow := canonicalFullForwardBox_isRicciFlowOn hin hc hsurv
  have hstart : RiemannianMetricComplete (G 0) := by
    change RiemannianMetricComplete
      (SliceManifold.flowBoxMetric ordConnected_Iio hin hc A 0)
    rw [SliceManifold.flowBoxMetric_self]
    exact RiemannianMetricComplete.restrictOpen_of_isClosed _
      (nativeSlice_complete_connected hin hall hint hne ⟨0, hh⟩).1 A isClosed_univ
  have hRicBound (r : ℝ) (hr : r ∈ Icc 0 ε) (x : A) (w : TangentSpace (𝓡 4) x) :
      |ricciTensor (G r) x w w| ≤ (2 * K) * (G r).inner x w w := by
    rw [abs_of_nonneg
      (ricciTensor_nonnegative_of_curvatureOperator_nonnegative (G r) x (hRG r hr x) w)]
    have hu := metricRicciAt_le_half_scalar_mul_inner_of_curvatureOperator_nonnegative
      (G r) x (hRG r hr x) w
    rw [metricRicciAt_apply_eq_ricciTensor] at hu
    exact hu.trans (mul_le_mul_of_nonneg_right (by
      nlinarith [hbound x r hr, hnonneg x r hr]) (metric_inner_self_nonneg (G r) x w))
  let x₀ : A := ⟨Classical.choice inferInstance, by trivial⟩
  intro r hr
  let _ : ConnectedSpace (SliceManifold F r 4) :=
    (nativeSlice_complete_connected hin hall hint hne ⟨r, lt_of_le_of_lt hr.2 hεh⟩).2
  have hcomplete := worldline_metric_complete_of_ricci_bound hflow
    (Subset.rfl) hRicBound ha hr hstart
  have hpull := SliceManifold.flowBoxMetric_eq ordConnected_Iio hin hc A r
    (fun y _ => hsurv y hr)
  have hcpull : RiemannianMetricComplete
      (localPullMetric (SliceManifold.metric F r 4) (φ r hr)
        (SliceManifold.isLocalDiffeomorph_flowBoxMap ordConnected_Iio hin hc A r
          (fun y _ => hsurv y hr))) := hpull ▸ hcomplete
  have honto := worldline_surjective_of_complete_pullback (SliceManifold.metric F r 4)
    (φ r hr) (SliceManifold.isLocalDiffeomorph_flowBoxMap ordConnected_Iio hin hc A r
      (fun y _ => hsurv y hr))
    (SliceManifold.injective_flowBoxMap ordConnected_Iio hin hc A r
      (fun y _ => hsurv y hr)) x₀ hcpull
  refine ⟨hcomplete, ?_, honto⟩
  intro y
  obtain ⟨x, hx⟩ := honto y
  calc
    _ = metricScalarAt (G r) x :=
      ((hscalar r hr x).trans (congrArg (metricScalarAt (SliceManifold.metric F r 4)) hx)).symm
    _ ≤ 2 * K := hbound x r hr
end RicciFlow.VolumeDichotomy
