import IndexTheory.SpinCIndex.Applications.IntegralSmoothCoefficientNaturality
import IndexTheory.SpinCIndex.Applications.DeterminantRelativeClass4

/-! Conditional reduction of the original unsquared Chern image to equality in
the actual exterior relative cohomology group. The map from the punctured pair
is used only in its forward contravariant direction; no inverse or pair
isomorphism is needed. The positive integral Thom comparison remains an
explicit input, not a theorem asserted by this module. -/

noncomputable section
open Bundle Set Filter Topology DifferentialGeometry TensorProduct
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.DeterminantRelativeImage4
open IndexTheory.Index IndexTheory.Index.Spin4 IndexTheory.DeRham
open DifferentialGeometry.Topology
open DeterminantTotalSpaceGeometry4 DeterminantCurvatureExtension4
open DeterminantRelativeClass4 RelativeSmoothIntegration
open IntegralSmoothCohomologyMap IntegralSmoothCoefficientNaturality
open ProSuppliedConnectionConsumer ProDeterminantClosednessConsumer
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x) (RA : SpinCFrameRegularity4 A g q)
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : EuclideanSpace ℝ (Fin 4), ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
local notation "IT" => I.prod 𝓘(ℝ, ℂ)
local notation "V" => (exterior (C := C) : Set C.determinantCore.TotalSpace)

/-- Actual original zero-section pullback of an integral relative class on the exterior pair. -/
def zeroSectionIntegralClass (T : integralRelativeCohomology 2 V) :
    IndexTheory.Donaldson.IntegralH2 M :=
  integralSingularCohomologyMap 2
    ⟨Bundle.zeroSection ℂ C.determinantCore.Fiber, (zeroSection_contMDiff C).continuous⟩
    (integralRelativeToAbsoluteCohomology 2 V T)

/-- The remaining relative comparison suffices for the SAME unsquared canonical curvature image. -/
theorem curvature_image_of_relative (T : integralRelativeCohomology 2 V)
    (hT : relativeMap IT V 2 T = curvatureRelativeClass A g q RA hm hq) :
    IntegralRealSmoothComparison4.integralRealSmoothMap I
      (1 ⊗ₜ[ℤ] zeroSectionIntegralClass (C := C) T) =
      deRhamHom 2 (DifferentialForm.closedFormToDeRham 2
        ⟨suppliedFirstChernForm g q hm hq A RA,
          suppliedFirstChernForm_isClosed g q hm hq A RA⟩) := by
  rw [← absoluteMap_two_eq_existing]
  unfold zeroSectionIntegralClass
  rw [absoluteMap_natural (I := I) (J := IT) (Bundle.zeroSection ℂ C.determinantCore.Fiber)
    (zeroSection_contMDiff C), ← relativeMap_absolute, hT]
  exact curvatureRelativeClass_zeroSection A g q RA hm hq

omit [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
/-- The exterior embeds in the actual original punctured total space. -/
theorem exterior_mapsTo_punctured : Set.MapsTo (ContinuousMap.id C.determinantCore.TotalSpace)
    V {p : C.determinantCore.TotalSpace | p.snd ≠ 0} := by
  intro p hp
  have h := (mem_exterior_iff p).mp hp
  exact norm_pos_iff.mp (lt_trans (by norm_num) h)

omit [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
/-- The zero-section integral class is unchanged by the FORWARD map from the punctured pair. -/
theorem zeroSectionIntegralClass_forward
    (T : integralRelativeCohomology 2 {p : C.determinantCore.TotalSpace | p.snd ≠ 0}) :
    zeroSectionIntegralClass (C := C)
      (integralRelativeCohomologyMap 2 (ContinuousMap.id C.determinantCore.TotalSpace)
        (exterior_mapsTo_punctured (C := C)) T) =
      integralSingularCohomologyMap 2
        ⟨Bundle.zeroSection ℂ C.determinantCore.Fiber, (zeroSection_contMDiff C).continuous⟩
        (integralRelativeToAbsoluteCohomology 2
          {p : C.determinantCore.TotalSpace | p.snd ≠ 0} T) := by
  unfold zeroSectionIntegralClass
  have h := LinearMap.congr_fun (integralRelativeToAbsoluteCohomology_natural 2
    (ContinuousMap.id C.determinantCore.TotalSpace) (exterior_mapsTo_punctured (C := C))) T
  rw [integralSingularCohomologyMap_id] at h
  exact congrArg (integralSingularCohomologyMap 2
    ⟨Bundle.zeroSection ℂ C.determinantCore.Fiber, (zeroSection_contMDiff C).continuous⟩) h

/-- Compare the forward integral Thom image on the exterior pair; no inverse pair map is assumed. -/
theorem curvature_image_of_punctured_relative
    (T : integralRelativeCohomology 2 {p : C.determinantCore.TotalSpace | p.snd ≠ 0})
    (hT : relativeMap IT V 2
      (integralRelativeCohomologyMap 2 (ContinuousMap.id C.determinantCore.TotalSpace)
        (exterior_mapsTo_punctured (C := C)) T) = curvatureRelativeClass A g q RA hm hq) :
    IntegralRealSmoothComparison4.integralRealSmoothMap I
      (1 ⊗ₜ[ℤ] integralSingularCohomologyMap 2
        ⟨Bundle.zeroSection ℂ C.determinantCore.Fiber, (zeroSection_contMDiff C).continuous⟩
        (integralRelativeToAbsoluteCohomology 2
          {p : C.determinantCore.TotalSpace | p.snd ≠ 0} T)) =
      deRhamHom 2 (DifferentialForm.closedFormToDeRham 2
        ⟨suppliedFirstChernForm g q hm hq A RA,
          suppliedFirstChernForm_isClosed g q hm hq A RA⟩) := by
  have h := curvature_image_of_relative A g q RA hm hq _ hT
  rw [zeroSectionIntegralClass_forward] at h
  exact h

end IndexTheory.SpinCIndex.DeterminantRelativeImage4
