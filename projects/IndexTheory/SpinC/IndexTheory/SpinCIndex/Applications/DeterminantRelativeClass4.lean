import IndexTheory.SpinCIndex.Applications.RelativeSmoothIntegration
import IndexTheory.SpinCIndex.Applications.DeterminantCurvatureSupport4

/-! The actual relative smooth curvature class on the original determinant total space.
Its relative-to-absolute and zero-section images are proved from literal integration.
The independent positive integral Thom-class comparison remains open. -/

noncomputable section
open Bundle Set Filter Topology DifferentialGeometry
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.DeterminantRelativeClass4
open IndexTheory.Index IndexTheory.Index.Spin4 IndexTheory.DeRham
open DeterminantTotalSpaceGeometry4 DeterminantCurvatureExtension4
open DeterminantCurvatureSupport4 RelativeSmoothIntegration
open ProSuppliedConnectionConsumer ProDeterminantClosednessConsumer
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "J" => I.prod 𝓘(ℝ, ℂ)

/-- Actual open exterior of radius two in the original determinant total space. -/
def exterior : TopologicalSpace.Opens C.determinantCore.TotalSpace :=
  ⟨{p | 4 < fiberNormSq C p}, isOpen_lt continuous_const (fiberNormSq_contMDiff C).continuous⟩

omit [IsManifold I ∞ M] in
theorem mem_exterior_iff (p : C.determinantCore.TotalSpace) :
    p ∈ exterior (C := C) ↔ 2 < ‖p.snd‖ := by
  change 4 < ‖p.snd‖ ^ 2 ↔ 2 < ‖p.snd‖
  constructor <;> intro h <;> nlinarith [norm_nonneg p.snd]

variable (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x) (RA : SpinCFrameRegularity4 A g q)
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))

theorem cutoffCurvatureForm_vanishes_exterior :
    ∀ p ∈ exterior (C := C), cutoffCurvatureForm A g q RA hm hq p = 0 :=
  fun p hp => cutoffCurvatureForm_eq_zero_of_norm_gt_two A g q RA hm hq p
    ((mem_exterior_iff p).mp hp)

/-- The relative smooth class of the actual cutoff curvature form on the original pair. -/
def curvatureRelativeClass : relCohomology J C.determinantCore.TotalSpace (exterior (C := C) : Set C.determinantCore.TotalSpace) 2 :=
  integrationClass _ 2 (cutoffCurvatureForm A g q RA hm hq)
    (cutoffCurvatureForm_vanishes_exterior A g q RA hm hq)
    (cutoffCurvatureForm_isClosed A g q RA hm hq)

/-- Its absolute image is the existing de Rham image of the same actual two-form. -/
theorem curvatureRelativeClass_absolute :
    relativeToAbsolute _ 2 (curvatureRelativeClass A g q RA hm hq) =
      deRhamHom 2 (DifferentialForm.closedFormToDeRham 2
        ⟨cutoffCurvatureForm A g q RA hm hq,
          cutoffCurvatureForm_isClosed A g q RA hm hq⟩) :=
  relativeToAbsolute_integrationClass _ 2 _ _ _

/-- Zero-section pullback of this absolute image is the actual supplied curvature class. -/
theorem curvatureRelativeClass_zeroSection :
    smoothCohomologyPullback (Bundle.zeroSection ℂ C.determinantCore.Fiber)
      (zeroSection_contMDiff C) 2
      (relativeToAbsolute _ 2 (curvatureRelativeClass A g q RA hm hq)) =
      deRhamHom 2 (DifferentialForm.closedFormToDeRham 2
        ⟨suppliedFirstChernForm g q hm hq A RA,
          suppliedFirstChernForm_isClosed g q hm hq A RA⟩) := by
  rw [curvatureRelativeClass_absolute]
  rw [← deRhamHom_naturality]
  congr 1
  rw [pullbackCohomologyMap_closedFormToDeRham]
  congr 1
  apply Subtype.ext
  exact cutoffCurvatureForm_zeroSection A g q RA hm hq

end IndexTheory.SpinCIndex.DeterminantRelativeClass4
