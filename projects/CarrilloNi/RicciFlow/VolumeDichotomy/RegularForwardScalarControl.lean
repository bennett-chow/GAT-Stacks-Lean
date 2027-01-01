/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularLimitWorldlines
import RicciFlow.VolumeDichotomy.WorldlineOrdinaryRecovery
import RicciFlow.VolumeDichotomy.WorldlineNativeSolution
import RicciFlow.Bamler.MetricFlow.ChartRealizationProof

/-! Actual full forward flow-box scalar control from native regular charts. -/
noncomputable section
open Set Filter Function TopologicalSpace Bamler Bamler.MetricFlow
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Geometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
universe u

/-- The native full forward flow-box chart transfers chart scalar time bounds.
Continuity at its initial time uses the actual Ricci flow on the closed slab. -/
theorem forwardFlowBoxScalarControl_of_chart_bounds
    {h : ℝ} (F : MetricFlow.{u} (Iio h)) (hIn : (Iio h).Nontrivial)
    (hc : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    (n : ℕ) {C : ℝ}
    (hforward : ∀ a < h, ∀ b < h, a ≤ b → ∀ x : SliceManifold F a n,
      b ∈ (F.regularPartSpacetime ordConnected_Iio hIn hc).survivalTimes (x : F.regularPart))
    (hchart : ∀ (φ : F.RegularChart) (s : ℝ), s ∈ φ.openTimes → ∀ x : φ.Carrier,
      |deriv (fun r => metricScalarAt (φ.metric r) x) s| ≤
        C * metricScalarAt (φ.metric s) x ^ 2) :
    ForwardFlowBoxScalarControl F ordConnected_Iio hIn hc n C := by
  have hsurv {a b : ℝ} (ha : a < h) (hb : b < h) (hab : a ≤ b) :
      ∀ y ∈ (⊤ : Opens (SliceManifold F a n)), Icc a b ⊆
        (F.regularPartSpacetime ordConnected_Iio hIn hc).survivalTimes (y : F.regularPart) := by
    intro y _ s hs
    exact hforward a ha s (hs.2.trans_lt hb) hs.1 y
  constructor
  · intro a b ha hb hab z
    have ha' : a < h := interior_subset (s := Iio h) ha
    have hb' : b < h := interior_subset (s := Iio h) hb
    rcases hab.eq_or_lt with rfl | hlt
    · rw [Icc_self]
      exact continuousOn_singleton _ _
    have hflow := SliceManifold.isRicciFlowOn_flowBoxMetric ordConnected_Iio hIn hc
      (⊤ : Opens (SliceManifold F a n)) (hsurv ha' hb' hab)
    have hSol := nativeWorldlineClosedSolution_isSolutionOn hflow hlt (Subset.refl _)
    have ht := hSol.scalarCont.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun s hs => ⟨hs,mem_univ z⟩)
    change ContinuousOn (fun s => metricScalarAt
      (SliceManifold.flowBoxMetric ordConnected_Iio hIn hc ⊤ s) z) (Icc a b) at ht
    exact ht
  · intro a b ha hb hab z s hs
    have ha' : a < h := interior_subset (s := Iio h) ha
    have hb' : b < h := interior_subset (s := Iio h) hb
    have hflow := SliceManifold.isRicciFlowOn_flowBoxMetric ordConnected_Iio hIn hc
      (⊤ : Opens (SliceManifold F a n)) (hsurv ha' hb' hab)
    have hSol := nativeWorldlineClosedSolution_isSolutionOn hflow (hs.1.trans hs.2)
      (Subset.refl _)
    have hd := (hSol.scalarTime (Ioo_subset_Icc_self hs) (Subset.refl _) z).differentiableAt
      (Icc_mem_nhds hs.1 hs.2)
    change DifferentiableAt ℝ (fun r => metricScalarAt
      (SliceManifold.flowBoxMetric ordConnected_Iio hIn hc ⊤ r) z) s at hd
    refine ⟨hd,?_⟩
    have hf : ∀ y ∈ (⊤ : Opens (SliceManifold F a n)), Ioo a h ⊆
        (F.regularPartSpacetime ordConnected_Iio hIn hc).survivalTimes (y : F.regularPart) := by
      intro y _ r hr
      exact hforward a ha' r hr.2 hr.1.le y
    let φ := RegularChart.flowBox ordConnected_Iio hIn hc
      (⊤ : Opens (SliceManifold F a n)) ordConnected_Ioo
      (fun _ hr => hr.2) (fun r hr => mem_nhdsWithin_of_mem_nhds
        (isOpen_Ioo.mem_nhds hr)) hf
    have hst : s ∈ Ioo a h := ⟨hs.1,hs.2.trans hb'⟩
    have hφ : s ∈ φ.openTimes := ⟨hst,mem_nhdsWithin_of_mem_nhds
      (isOpen_Ioo.mem_nhds hst)⟩
    exact hchart φ s hφ z

/-- Intrinsic four-regular slices and the actual curvature cone establish
forward survival; the only scalar input is the already derived chart estimate. -/
theorem forwardFlowBoxScalarControl_of_regular_intrinsic_limit
    {h : ℝ} (F : MetricFlow.{u} (Iio h)) (hIn : (Iio h).Nontrivial)
    (hc : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    (hint : F.IsIntrinsic) (hne : ∀ t : Iio h, Nonempty (F.Slice t))
    (hreg : ∀ (t : Iio h) (y : F.Slice t), F.HasLocalDimension ⟨t,y⟩ 4)
    (hcone : ∀ (φ : F.RegularChart) (s : ℝ), s ∈ φ.openTimes → ∀ y : φ.Carrier,
      metricAlgebraicCurvatureTensorAt (φ.metric s) y ∈ algebraicCurvatureOperatorNonnegativeCone)
    {C : ℝ} (hchart : ∀ (φ : F.RegularChart) (s : ℝ), s ∈ φ.openTimes → ∀ x : φ.Carrier,
      |deriv (fun r => metricScalarAt (φ.metric r) x) s| ≤
        C * metricScalarAt (φ.metric s) x ^ 2) :
    ForwardFlowBoxScalarControl F ordConnected_Iio hIn hc 4 C := by
  apply forwardFlowBoxScalarControl_of_chart_bounds F hIn hc 4 _ hchart
  intro a ha b hb hab x
  exact forward_survival_of_regular_intrinsic_limit F hc hint hne hreg hcone ha hb hab x

end RicciFlow.VolumeDichotomy
