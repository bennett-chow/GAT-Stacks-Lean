/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularForwardScalarControl
import RicciFlow.VolumeDichotomy.ScalarWorldlineControl
import DifferentialGeometry.Geometry.Curvature.Bounds.RicciUpper
import DifferentialGeometry.Geometry.Curvature.RicciRestriction

/-! Scalar variation and zero persistence on actual full forward worldlines. -/
noncomputable section
open Set Filter Function TopologicalSpace Bamler Bamler.MetricFlow
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Geometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
universe u

/-- The canonical slice scalar inherits sign from the genuine regular charts. -/
theorem sliceMetric_scalar_nonneg_of_regular_charts
    {I : Set ℝ} (F : MetricFlow.{u} I) (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (t : ℝ) (n : ℕ)
    (hS : ∀ (φ : F.RegularChart), t ∈ φ.openTimes →
      ∀ x, 0 ≤ metricScalarAt (φ.metric t) x) :
    ∀ x, 0 ≤ metricScalarAt (SliceManifold.metric F t n) x := by
  let : SigmaCompactSpace (SliceManifold F t n) := SliceManifold.sigmaCompactSpace hI hIn
  intro x
  obtain ⟨φ,⟨ht,hn⟩,a,rfl⟩ := x.exists_eq_toSliceManifold
  have hb := hS φ ht a
  rw [← φ.localPullMetric_sliceMetric ht hn,metricScalarAt_localPull] at hb
  exact hb

/-- Quantitative scalar variation and two-way zero persistence on the actual
canonical full forward slice map, conditional only on its established survival. -/
theorem forward_flowBox_scalar_variation_and_zero_iff
    {I : Set ℝ} (F : MetricFlow.{u} I) (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (hc : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    (n : ℕ) {C a b : ℝ} (hC : 0 ≤ C)
    (htime : ForwardFlowBoxScalarControl F hI hIn hc n C)
    (ha : a ∈ interior I) (hb : b ∈ interior I) (hab : a ≤ b)
    (hsurv : ∀ y ∈ (⊤ : Opens (SliceManifold F a n)), Icc a b ⊆
      (F.regularPartSpacetime hI hIn hc).survivalTimes (y : F.regularPart))
    (hS : ∀ s ∈ Icc a b, ∀ y : SliceManifold F s n,
      0 ≤ metricScalarAt (SliceManifold.metric F s n) y)
    (x : SliceManifold F a n) :
    let hbr := fun y hy => hsurv y hy (right_mem_Icc.mpr hab)
    let Φ := SliceManifold.flowBoxMap hI hIn hc ⊤ b hbr
    let Sa := metricScalarAt (SliceManifold.metric F a n) x
    let Sb := metricScalarAt (SliceManifold.metric F b n) (Φ ⟨x,by trivial⟩)
    |Sb-Sa| ≤ C*(b-a)*Sa*Sb ∧ (Sa = 0 ↔ Sb = 0) := by
  intro hbr Φ Sa Sb
  let A : Opens (SliceManifold F a n) := ⊤
  let z : A := ⟨x,by trivial⟩
  let G := SliceManifold.flowBoxMetric hI hIn hc A
  have hscalar (s : ℝ) (hs : s ∈ Icc a b) :
      metricScalarAt (G s) z = metricScalarAt (SliceManifold.metric F s n)
        (SliceManifold.flowBoxMap hI hIn hc A s (fun y hy => hsurv y hy hs) z) := by
    dsimp only [G]
    rw [SliceManifold.flowBoxMetric_eq hI hIn hc A s (fun y hy => hsurv y hy hs)]
    exact metricScalarAt_localPull _ _ _ z
  have hnonneg : ∀ s ∈ Icc a b, 0 ≤ metricScalarAt (G s) z := by
    intro s hs
    rw [hscalar s hs]
    exact hS s hs _
  have hstart : metricScalarAt (G a) z = Sa := by
    dsimp only [G]
    rw [SliceManifold.flowBoxMetric_self hI hIn hc A,metricScalarAt_restrictOpen]
  have hend : metricScalarAt (G b) z = Sb := hscalar b (right_mem_Icc.mpr hab)
  have hvar := scalar_worldline_variation hab hC (htime.continuous a b ha hb hab z)
    hnonneg (htime.derivative a b ha hb hab z)
  have hzero := scalar_worldline_zero_iff hab hC (htime.continuous a b ha hb hab z)
    hnonneg (htime.derivative a b ha hb hab z)
  rw [hstart,hend] at hvar hzero
  exact ⟨hvar,hzero⟩

/-- On an intrinsic all-four-regular limit, the actual chart estimate propagates
scalar zero along every genuine forward worldline, with quantitative variation. -/
theorem forward_scalar_variation_and_zero_iff_of_regular_intrinsic_limit
    {h : ℝ} (F : MetricFlow.{u} (Iio h)) (hIn : (Iio h).Nontrivial)
    (hc : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    (hint : F.IsIntrinsic) (hne : ∀ t : Iio h, Nonempty (F.Slice t))
    (hreg : ∀ (t : Iio h) (y : F.Slice t), F.HasLocalDimension ⟨t,y⟩ 4)
    (hcone : ∀ (φ : F.RegularChart) (s : ℝ), s ∈ φ.openTimes → ∀ y : φ.Carrier,
      metricAlgebraicCurvatureTensorAt (φ.metric s) y ∈ algebraicCurvatureOperatorNonnegativeCone)
    {C : ℝ} (hC : 0 ≤ C)
    (hchart : ∀ (φ : F.RegularChart) (s : ℝ), s ∈ φ.openTimes → ∀ x : φ.Carrier,
      |deriv (fun r => metricScalarAt (φ.metric r) x) s| ≤
        C * metricScalarAt (φ.metric s) x ^ 2)
    {a b : ℝ} (ha : a < h) (hb : b < h) (hab : a ≤ b) (x : SliceManifold F a 4) :
    let hbr := fun y (_ : y ∈ (⊤ : Opens (SliceManifold F a 4))) =>
      forward_survival_of_regular_intrinsic_limit F hc hint hne hreg hcone ha hb hab y
    let Φ := SliceManifold.flowBoxMap ordConnected_Iio hIn hc ⊤ b hbr
    let Sa := metricScalarAt (SliceManifold.metric F a 4) x
    let Sb := metricScalarAt (SliceManifold.metric F b 4) (Φ ⟨x,by trivial⟩)
    |Sb-Sa| ≤ C*(b-a)*Sa*Sb ∧ (Sa = 0 ↔ Sb = 0) := by
  intro hbr Φ Sa Sb
  have hsurv : ∀ y ∈ (⊤ : Opens (SliceManifold F a 4)), Icc a b ⊆
      (F.regularPartSpacetime ordConnected_Iio hIn hc).survivalTimes (y : F.regularPart) := by
    intro y _ r hr
    exact forward_survival_of_regular_intrinsic_limit F hc hint hne hreg hcone
      ha (hr.2.trans_lt hb) hr.1 y
  have hS (s : ℝ) (_hs : s ∈ Icc a b) :
      ∀ y, 0 ≤ metricScalarAt (SliceManifold.metric F s 4) y :=
    sliceMetric_scalar_nonneg_of_regular_charts F ordConnected_Iio hIn s 4
      (fun φ ht y => metricScalarAt_nonnegative_of_curvatureOperator_nonnegative
        (φ.metric s) y (hcone φ s ht y))
  exact forward_flowBox_scalar_variation_and_zero_iff F ordConnected_Iio hIn hc 4 hC
    (forwardFlowBoxScalarControl_of_regular_intrinsic_limit F hIn hc hint hne hreg hcone hchart)
    (isOpen_Iio.interior_eq.ge ha) (isOpen_Iio.interior_eq.ge hb) hab hsurv hS x

end RicciFlow.VolumeDichotomy
