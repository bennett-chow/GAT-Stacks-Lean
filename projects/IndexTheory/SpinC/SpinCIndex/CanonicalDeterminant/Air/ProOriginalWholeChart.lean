import SpinCIndex.CanonicalDeterminant.Air.ProPositiveDeterminantClass
import SpinCIndex.CanonicalDeterminant.Air.ProComplexModelImageCanonical
import IndexTheory.SpinCIndex.Applications.DeterminantFiniteDetection4
import IndexTheory.SpinCIndex.Applications.DeterminantRelativeImage4
import IndexTheory.SpinCIndex.Applications.ComplexThomModelComparison
noncomputable section
open Bundle Set Topology
open scoped Manifold ContDiff
namespace SpinCIndexProOriginalWholeChart
open DifferentialGeometry.Topology
open IndexTheory.Index IndexTheory.Index.Spin4
open DeterminantAssociatedHomeomorph4 DeterminantAssociatedCharts4 DeterminantOrbitBase4
open DeterminantIntegralClass4 DeterminantCircle4
open IndexTheory.SpinCIndex.DeterminantLocalChart4
variable {H M : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  [TopologicalSpace M] [ChartedSpace H M] {ι : Type*}
  (C : SpinCCocycle4 I M ι)

/-- The original chart goes to the actual associated chart over the same base point. -/
theorem chart_inverse_mem (i : ι) (p : chartBase C i × ℂ) :
    ((inverseMap C) (chartEmbedding C i p)).proj ∈ (principalChart C i).baseSet := by
  change baseHomeomorph C (((totalEquiv C).symm (chartEmbedding C i p)).proj) ∈ C.baseSet i
  rw [inverse_proj,(baseHomeomorph C).apply_symm_apply,chartEmbedding_proj]
  exact p.1.property

/-- The literal map from the original whole product chart into the associated chart. -/
def associatedChartMap (i : ι) :
    C(chartBase C i × ℂ,OrbitLineLocalThom.ChartTotal (-1) (principalChart C i)) :=
  ⟨fun p => ⟨inverseMap C (chartEmbedding C i p),chart_inverse_mem C i p⟩,
    ((inverseMap C).continuous.comp (chartEmbedding_contMDiff C i).continuous).subtype_mk _⟩

theorem associated_coordinate (i : ι) :
    (OrbitLineLocalThom.coordinate (-1) (principalChart C i)).comp (associatedChartMap C i) =
      (⟨Prod.snd,continuous_snd⟩ : C(chartBase C i × ℂ,ℂ)) := by
  apply ContinuousMap.ext
  intro p
  have h := congrArg Prod.snd (inverse_chart C i (chartEmbedding C i p)
    (by rw [chartEmbedding_proj]; exact p.1.property))
  rw [chartEmbedding_localTriv] at h
  exact h

/-- The original entire chart as a continuous map. -/
def originalChartMap (i : ι) : C(chartBase C i × ℂ,C.determinantCore.TotalSpace) :=
  ⟨chartEmbedding C i,(chartEmbedding_contMDiff C i).continuous⟩

theorem originalChartMap_punctured (i : ι) :
    MapsTo (originalChartMap C i) (Prod.snd ⁻¹' ComplexLocalThomClass.puncturedPlane)
      (puncturedDeterminant C) := by
  intro p hp hz
  apply hp
  apply norm_eq_zero.mp
  calc
    ‖p.2‖ = ‖(chartEmbedding C i p).snd‖ := (chartEmbedding_norm C i p).symm
    _ = 0 := by change ‖(originalChartMap C i p).snd‖ = 0; rw [hz,norm_zero]

theorem associatedChartMap_punctured (i : ι) :
    MapsTo (associatedChartMap C i) (Prod.snd ⁻¹' ComplexLocalThomClass.puncturedPlane)
      (OrbitLineLocalThom.puncturedChart (-1) (principalChart C i)) := by
  intro p hp
  exact inverseMap_punctured C (originalChartMap_punctured C i hp)

variable [CompactSpace M]

theorem thomClass_whole_chart (i : ι) :
    integralRelativeCohomologyMap 2 (originalChartMap C i) (originalChartMap_punctured C i)
      (thomClass C) =
      integralRelativeCohomologyMap 2 (⟨Prod.snd,continuous_snd⟩ : C(chartBase C i × ℂ,ℂ))
        (fun _ hp => hp) ComplexLocalThomClass.normalizedClass := by
  have h := congrArg
    (integralRelativeCohomologyMap 2 (associatedChartMap C i) (associatedChartMap_punctured C i))
    (OrbitLineGlobalThomChartIndependence.thomClass_restrict_chart (-1) (principalChart C i))
  unfold OrbitLineGlobalClassGluing.globalRestriction IntegralRelativeUnivPullback.globalRestriction
    OrbitLineLocalThom.localClass at h
  erw [← LinearMap.comp_apply,← integralRelativeCohomologyMap_comp,
    ← LinearMap.comp_apply,← integralRelativeCohomologyMap_comp] at h
  have hcoord : integralRelativeCohomologyMap 2
      ((OrbitLineLocalThom.coordinate (-1) (principalChart C i)).comp (associatedChartMap C i))
      ((OrbitLineLocalThom.coordinate_mapsTo (-1) (principalChart C i)).comp
        (associatedChartMap_punctured C i)) =
      integralRelativeCohomologyMap 2 (⟨Prod.snd,continuous_snd⟩ : C(chartBase C i × ℂ,ℂ))
        (show MapsTo (Prod.snd : chartBase C i × ℂ → ℂ)
          (Prod.snd ⁻¹' ComplexLocalThomClass.puncturedPlane) ComplexLocalThomClass.puncturedPlane
          from fun _ hp => hp) := by
    congr 1
    exact associated_coordinate C i
  erw [hcoord] at h
  unfold thomClass
  rw [← LinearMap.comp_apply,← integralRelativeCohomologyMap_comp]
  exact h

/-- The same independently calibrated positive integral class has the actual whole-chart restriction. -/
theorem positiveThomClass_whole_chart (i : ι) :
    integralRelativeCohomologyMap 2 (originalChartMap C i) (originalChartMap_punctured C i)
      (SpinCIndexProPositiveDeterminantClass.positiveDeterminantThomClass C) =
      integralRelativeCohomologyMap 2 (⟨Prod.snd,continuous_snd⟩ : C(chartBase C i × ℂ,ℂ))
        (fun _ hp => hp) SpinCIndexProComplexCalibration.positiveThomClass := by
  simp only [SpinCIndexProPositiveDeterminantClass.positiveDeterminantThomClass,
    map_zsmul,thomClass_whole_chart,SpinCIndexProComplexCalibration.positiveThomClass]

omit [CompactSpace M] in
/-- The forward identity map retains the entire original chart and sends exterior to punctured support. -/
theorem chart_exterior_to_punctured (i : ι) :
    MapsTo (ContinuousMap.id (chartBase C i × ℂ))
      (IndexTheory.SpinCIndex.DeterminantChartRelative4.chartExterior (C := C) i)
      (Prod.snd ⁻¹' ComplexLocalThomClass.puncturedPlane) := by
  intro p hp
  change p.2 ≠ 0
  exact norm_pos_iff.mp (lt_trans (by norm_num) hp)

/-- Whole-chart restriction commutes with the actual FORWARD exterior-pair map. -/
theorem positiveThomClass_forward_whole_chart (i : ι) :
    integralRelativeCohomologyMap 2 (originalChartMap C i)
      (IndexTheory.SpinCIndex.DeterminantChartRelative4.chartEmbedding_mapsTo_exterior (C := C) i)
      (integralRelativeCohomologyMap 2 (ContinuousMap.id C.determinantCore.TotalSpace)
        (IndexTheory.SpinCIndex.DeterminantRelativeImage4.exterior_mapsTo_punctured (C := C))
        (SpinCIndexProPositiveDeterminantClass.positiveDeterminantThomClass C)) =
      integralRelativeCohomologyMap 2 (⟨Prod.snd,continuous_snd⟩ : C(chartBase C i × ℂ,ℂ))
        (IndexTheory.SpinCIndex.DeterminantChartRelative4.snd_mapsTo_exterior (C := C) i)
        (integralRelativeCohomologyMap 2 (ContinuousMap.id ℂ)
          IndexTheory.SpinCIndex.ComplexThomIntegralTestCycle.exterior_subset_punctured
          SpinCIndexProComplexCalibration.positiveThomClass) := by
  have h := congrArg
    (integralRelativeCohomologyMap 2 (ContinuousMap.id (chartBase C i × ℂ)) (chart_exterior_to_punctured C i))
    (positiveThomClass_whole_chart C i)
  erw [← LinearMap.comp_apply,← integralRelativeCohomologyMap_comp,
    ← LinearMap.comp_apply,← integralRelativeCohomologyMap_comp] at h
  erw [← LinearMap.comp_apply,← integralRelativeCohomologyMap_comp,
    ← LinearMap.comp_apply,← integralRelativeCohomologyMap_comp]
  exact h

open DifferentialGeometry IndexTheory.DeRham IndexTheory.SpinCIndex
open IntegralSmoothCohomologyMap IntegralSmoothCoefficientNaturality
open DeterminantRelativeClass4 ProSuppliedConnectionConsumer ProDeterminantClosednessConsumer

variable [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x) (RA : SpinCFrameRegularity4 A g q)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : EuclideanSpace ℝ (Fin 4), ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
local notation "IT" => I.prod 𝓘(ℝ, ℂ)
local notation "V" => (exterior (C := C) : Set C.determinantCore.TotalSpace)

/-- The original positive integral Thom class has the actual global exterior curvature image. -/
theorem positiveThomClass_global_curvature_image :
    relativeMap IT V 2
      (integralRelativeCohomologyMap 2 (ContinuousMap.id C.determinantCore.TotalSpace)
        (DeterminantRelativeImage4.exterior_mapsTo_punctured (C := C))
        (SpinCIndexProPositiveDeterminantClass.positiveDeterminantThomClass C)) =
      curvatureRelativeClass A g q RA hm hq := by
  apply DeterminantFiniteDetection4.unique_of_chart_pullbacks C
  intro i
  let W := DeterminantChartRelative4.chartExterior (C := C) i
  let T := integralRelativeCohomologyMap 2 (ContinuousMap.id C.determinantCore.TotalSpace)
    (DeterminantRelativeImage4.exterior_mapsTo_punctured (C := C))
    (SpinCIndexProPositiveDeterminantClass.positiveDeterminantThomClass C)
  let Z := integralRelativeCohomologyMap 2 (ContinuousMap.id ℂ)
    ComplexThomIntegralTestCycle.exterior_subset_punctured SpinCIndexProComplexCalibration.positiveThomClass
  calc
    _ = relativeMap IT W 2 (integralRelativeCohomologyMap 2 (originalChartMap C i)
        (DeterminantChartRelative4.chartEmbedding_mapsTo_exterior (C := C) i) T) :=
      (relativeMap_natural W V (chartEmbedding C i) (chartEmbedding_contMDiff C i)
        (DeterminantChartRelative4.chartEmbedding_mapsTo_exterior (C := C) i) 2 T).symm
    _ = relativeMap IT W 2 (integralRelativeCohomologyMap 2
        (⟨Prod.snd,continuous_snd⟩ : C(chartBase C i × ℂ,ℂ))
        (DeterminantChartRelative4.snd_mapsTo_exterior (C := C) i) Z) :=
      congrArg (relativeMap IT W 2) (positiveThomClass_forward_whole_chart C i)
    _ = relCohomologyMap (Prod.snd : chartBase C i × ℂ → ℂ) contMDiff_snd
        (DeterminantChartRelative4.snd_mapsTo_exterior (C := C) i) 2
        (relativeMap 𝓘(ℝ, ℂ) (ComplexCutoffRelativeClass.exterior : Set ℂ) 2 Z) :=
      relativeMap_natural W (ComplexCutoffRelativeClass.exterior : Set ℂ) Prod.snd contMDiff_snd
        (DeterminantChartRelative4.snd_mapsTo_exterior (C := C) i) 2 Z
    _ = relCohomologyMap (Prod.snd : chartBase C i × ℂ → ℂ) contMDiff_snd
        (DeterminantChartRelative4.snd_mapsTo_exterior (C := C) i) 2
        ComplexCutoffRelativeClass.curvatureRelativeClass := by
      rw [show relativeMap 𝓘(ℝ, ℂ) (ComplexCutoffRelativeClass.exterior : Set ℂ) 2 Z =
        ComplexCutoffRelativeClass.curvatureRelativeClass from
          SpinCIndexProComplexModelImage.positiveThomClass_forward_curvature_image]
    _ = _ := (DeterminantChartRelative4.curvatureRelativeClass_chart A g q RA hm hq i).symm

open scoped TensorProduct
/-- The unsquared canonical image of the SAME independently defined positive determinant Chern class. -/
theorem positiveDeterminantClass_curvature_image :
    IntegralRealSmoothComparison4.integralRealSmoothMap I
      ((1 : ℝ) ⊗ₜ[ℤ] SpinCIndexProPositiveDeterminantClass.positiveDeterminantClass C) =
      deRhamHom 2 (DifferentialForm.closedFormToDeRham 2
        ⟨suppliedFirstChernForm g q hm hq A RA,
          suppliedFirstChernForm_isClosed g q hm hq A RA⟩) :=
  DeterminantRelativeImage4.curvature_image_of_punctured_relative A g q RA hm hq
    (SpinCIndexProPositiveDeterminantClass.positiveDeterminantThomClass C)
    (positiveThomClass_global_curvature_image C A g q RA hm hq)

end SpinCIndexProOriginalWholeChart
