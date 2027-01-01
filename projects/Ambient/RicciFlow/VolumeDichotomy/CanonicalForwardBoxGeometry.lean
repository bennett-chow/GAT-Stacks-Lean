/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.CanonicalNativeSliceGeometry
import RicciFlow.VolumeDichotomy.TangentGoodSliceFunctions
import RicciFlow.Bamler.MetricFlow.FlowBoxMetric
import RicciFlow.Bamler.MetricFlow.FlowBoxMapSpacetime

/-! # Genuine whole-slice forward flow-box geometry of the Gaussian coordinate -/
noncomputable section
open Bundle Set Filter Bamler Bamler.MetricFlow DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Geometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
universe u
variable {h : ℝ} {F : MetricFlow.{u} (Iio h)}

/-- Every point of the full initial slice survives through the closed right
window, from actual complete connected slices and native Ricci nonnegativity. -/
theorem canonicalFullForwardBox_survival
    (hin : (Iio h).Nontrivial)
    (hc : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    (hall : ∀ t : Iio h, ∀ x : F.Slice t, F.HasLocalDimension ⟨t, x⟩ 4)
    (hint : F.IsIntrinsic) (hne : ∀ t : Iio h, Nonempty (F.Slice t))
    (hcone : AmbientRegularCurvatureCone F) {a d : ℝ} (had : a ≤ d) (hd : d < h) :
    ∀ y : SliceManifold F a 4, Icc a d ⊆
      (F.regularPartSpacetime ordConnected_Iio hin hc).survivalTimes (y : F.regularPart) := by
  intro y r hr
  apply worldline_survives_forward_of_complete_connected_nonneg_ricci F
    ordConnected_Iio hin hc 4 y
    (by rw [isOpen_Iio.interior_eq]; exact lt_of_le_of_lt had hd)
    (by rw [isOpen_Iio.interior_eq]; exact lt_of_le_of_lt hr.2 hd) hr.1
  · intro s hs
    exact (nativeSlice_complete_connected hin hall hint hne ⟨s, interior_subset hs⟩).2
  · intro s hs
    exact (nativeSlice_complete_connected hin hall hint hne ⟨s, interior_subset hs⟩).1
  · intro s _
    exact nativeSlice_ricci_nonneg_of_ambient_cone hin hcone s

/-- The actual coordinate at each native flow-box slice point, extended
arbitrarily outside the closed window. -/
def InteriorGaussianSplit.fullForwardBoxCoordinate (L : InteriorGaussianSplit F)
    (hin : (Iio h).Nontrivial)
    (hc : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    (a d : ℝ) (hd : d < h)
    (hsurv : ∀ y : SliceManifold F a 4, Icc a d ⊆
      (F.regularPartSpacetime ordConnected_Iio hin hc).survivalTimes (y : F.regularPart))
    (r : ℝ) (x : (⊤ : TopologicalSpace.Opens (SliceManifold F a 4))) : ℝ := by
  classical
  exact if hr : r ∈ Icc a d then
    L.lineCoordinate ⟨r, lt_of_le_of_lt hr.2 hd⟩
      (SliceManifold.flowBoxSlice ordConnected_Iio hin hc ⊤ r
        (lt_of_le_of_lt hr.2 hd) (fun y _ => hsurv y hr) x)
  else 0

/-- Literal representation by the actual native smooth flow-box slice map. -/
theorem InteriorGaussianSplit.fullForwardBoxCoordinate_eq (L : InteriorGaussianSplit F)
    (hin : (Iio h).Nontrivial)
    (hc : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    (a d : ℝ) (hd : d < h)
    (hsurv : ∀ y : SliceManifold F a 4, Icc a d ⊆
      (F.regularPartSpacetime ordConnected_Iio hin hc).survivalTimes (y : F.regularPart))
    {r : ℝ} (hr : r ∈ Icc a d) :
    L.fullForwardBoxCoordinate hin hc a d hd hsurv r =
      L.nativeSliceCoordinate ⟨r, lt_of_le_of_lt hr.2 hd⟩ ∘
        SliceManifold.flowBoxMap ordConnected_Iio hin hc ⊤ r (fun y _ => hsurv y hr) := by
  funext x
  simp only [fullForwardBoxCoordinate, dite_eq_left hr]
  rfl

/-- At the initial time, the actual full flow-box coordinate is precisely the
canonical coordinate of the original complete slice. -/
theorem InteriorGaussianSplit.fullForwardBoxCoordinate_self (L : InteriorGaussianSplit F)
    (hin : (Iio h).Nontrivial)
    (hc : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    (a d : ℝ) (had : a ≤ d) (hd : d < h)
    (hsurv : ∀ y : SliceManifold F a 4, Icc a d ⊆
      (F.regularPartSpacetime ordConnected_Iio hin hc).survivalTimes (y : F.regularPart))
    (x : (⊤ : TopologicalSpace.Opens (SliceManifold F a 4))) :
    L.fullForwardBoxCoordinate hin hc a d hd hsurv a x =
      L.nativeSliceCoordinate ⟨a, lt_of_le_of_lt had hd⟩ x.val := by
  rw [L.fullForwardBoxCoordinate_eq hin hc a d hd hsurv (left_mem_Icc.mpr had)]
  change L.nativeSliceCoordinate ⟨a, lt_of_le_of_lt had hd⟩
    (SliceManifold.flowBoxMap ordConnected_Iio hin hc ⊤ a _ x) = _
  rw [SliceManifold.flowBoxMap_self]

/-- The native forward metric is a genuine Ricci flow on the closed window. -/
theorem canonicalFullForwardBox_isRicciFlowOn
    (hin : (Iio h).Nontrivial)
    (hc : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    {a d : ℝ}
    (hsurv : ∀ y : SliceManifold F a 4, Icc a d ⊆
      (F.regularPartSpacetime ordConnected_Iio hin hc).survivalTimes (y : F.regularPart)) :
    IsRicciFlowOn
      (SliceManifold.flowBoxMetric ordConnected_Iio hin hc
        (⊤ : TopologicalSpace.Opens (SliceManifold F a 4))) (Icc a d) :=
  SliceManifold.isRicciFlowOn_flowBoxMetric ordConnected_Iio hin hc ⊤ (fun y _ => hsurv y)

/-- Actual nonnegative Ricci is transported by the actual native flow-box map. -/
theorem canonicalFullForwardBox_ricci_nonneg
    (hin : (Iio h).Nontrivial)
    (hc : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    (hcone : AmbientRegularCurvatureCone F) {a d : ℝ}
    (hsurv : ∀ y : SliceManifold F a 4, Icc a d ⊆
      (F.regularPartSpacetime ordConnected_Iio hin hc).survivalTimes (y : F.regularPart))
    {r : ℝ} (hr : r ∈ Icc a d)
    (x : (⊤ : TopologicalSpace.Opens (SliceManifold F a 4)))
    (w : TangentSpace (𝓡 4) x) :
    0 ≤ ricciTensor (SliceManifold.flowBoxMetric ordConnected_Iio hin hc ⊤ r) x w w := by
  rw [SliceManifold.ricciTensor_flowBoxMetric ordConnected_Iio hin hc ⊤ r
    (fun y _ => hsurv y hr)]
  exact nativeSlice_ricci_nonneg_of_ambient_cone hin hcone r _ _

/-- The actual native forward coordinate is genuinely smooth, harmonic and
unit for the actual flow-box metric, even if the later image is proper. -/
theorem InteriorGaussianSplit.fullForwardBoxCoordinate_geometry (L : InteriorGaussianSplit F)
    (hin : (Iio h).Nontrivial)
    (hc : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    (hall : ∀ t : Iio h, ∀ x : F.Slice t, F.HasLocalDimension ⟨t, x⟩ 4)
    (hint : F.IsIntrinsic) (hne : ∀ t : Iio h, Nonempty (F.Slice t))
    (hcone : AmbientRegularCurvatureCone F) (a d : ℝ) (hd : d < h)
    (hsurv : ∀ y : SliceManifold F a 4, Icc a d ⊆
      (F.regularPartSpacetime ordConnected_Iio hin hc).survivalTimes (y : F.regularPart))
    {r : ℝ} (hr : r ∈ Icc a d) :
    let g := SliceManifold.flowBoxMetric ordConnected_Iio hin hc
      (⊤ : TopologicalSpace.Opens (SliceManifold F a 4)) r
    let b := L.fullForwardBoxCoordinate hin hc a d hd hsurv r
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ b ∧
      (∀ x, laplacian (LeviCivita g) g b x = 0) ∧ ∀ x, normGradSqFun g b x = 1 := by
  intro g b
  have hg := L.nativeSliceCoordinate_geometry hin hall hint hne hcone
    ⟨r, lt_of_le_of_lt hr.2 hd⟩
  dsimp only [b]
  rw [L.fullForwardBoxCoordinate_eq hin hc a d hd hsurv hr]
  exact smooth_harmonic_unit_comp_of_local_isometry g (SliceManifold.metric F r 4)
    (SliceManifold.flowBoxMap ordConnected_Iio hin hc ⊤ r (fun y _ => hsurv y hr))
    (SliceManifold.isLocalDiffeomorph_flowBoxMap ordConnected_Iio hin hc ⊤ r
      (fun y _ => hsurv y hr))
    (SliceManifold.injective_flowBoxMap ordConnected_Iio hin hc ⊤ r (fun y _ => hsurv y hr))
    (fun x w z => SliceManifold.inner_flowBoxMetric ordConnected_Iio hin hc ⊤ r
      (fun y _ => hsurv y hr) x w z) hg.1 hg.2.1 hg.2.2
end RicciFlow.VolumeDichotomy
