import IndexTheory.Index.ActualNativeCovectorCoefficient4
import IndexTheory.Index.RealCoefficientL2
import IndexTheory.Index.HermitianSectionChartL2
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualGlobalNativeOneL24
open ActualNativeCovectorCoefficient4 ActualCovectorNativeChart4 ActualExteriorChart4
open RealCoefficientL2 HermitianSectionChartL2 MetricComplexCotangent MetricCovectorFiniteFrame4
open Bundle Set Filter DifferentialGeometry MeasureTheory HermitianSectionL2
open DifferentialGeometry.Integral.Measure
open Spin4.WeakLocalization4 Spin4.VariationWeitzenbock4
open scoped Manifold ContDiff Topology
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  {g : SmoothRiemannianMetric I M} {κ : Type*} (Q : MetricCoframeCover g κ)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance inputRealNS : NormedSpace ℝ
    (L2Space (F := C4) (V := Q.complexCore.Fiber) I (riemannianVolumeMeasure I M g)) :=
  NormedSpace.restrictScalars ℝ ℂ _
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ R4))
variable (a b : M) (ρ η : C^∞⟮I,M;ℝ⟯)
  (hρa : tsupport (ρ : M → ℝ) ⊆ (chartAt H a).source)
  (hρb : tsupport (ρ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber b).baseSet)
  (hη : tsupport (η : M → ℝ) ⊆ Q.baseSet (Q.indexAt b))
  {χ : EuStd → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
  (hχa : tsupport χ ⊆ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) a)
  (V : R4)

/-- Native one-form evaluation of the ORIGINAL global L2 value in an arbitrary
common chart. Its scalar buffer is independent of the original H1 partition. -/
def globalNativeOneL2 :
    L2Space (F := C4) (V := Q.complexCore.Fiber) I (riemannianVolumeMeasure I M g) →L[ℝ]
      Lp ℝ 2 (volume : Measure EuStd) :=
  (compactMultiplier volume (nativeCoefficient a (cutoffFrameForm Q b η hη) χ V)
    (nativeCoefficient_contDiff a (cutoffFrameForm Q b η hη) hχ hχa V).continuous
    (nativeCoefficient_hasCompactSupport a (cutoffFrameForm Q b η hη) hχc V)).comp
    ((chartL2 I g a b ρ.contMDiff hρa hρb).restrictScalars ℝ)

/-- Exact actual AE action, including the Riemannian chart density map. -/
theorem globalNativeOneL2_ae
    (u : L2Space (F := C4) (V := Q.complexCore.Fiber) I (riemannianVolumeMeasure I M g)) :
    globalNativeOneL2 Q a b ρ η hρa hρb hη hχ hχc hχa V u =ᵐ[volume]
      (fun y => nativeCoefficient a (cutoffFrameForm Q b η hη) χ V y
        (chartL2 I g a b ρ.contMDiff hρa hρb u y)) :=
  compactMultiplier_ae volume (nativeCoefficient a (cutoffFrameForm Q b η hη) χ V)
    (nativeCoefficient_contDiff a (cutoffFrameForm Q b η hη) hχ hχa V).continuous
    (nativeCoefficient_hasCompactSupport a (cutoffFrameForm Q b η hη) hχc V)
    (chartL2 I g a b ρ.contMDiff hρa hρb u)

/-- The whole actual smooth native formula precedes any differentiation. -/
theorem globalNativeOneL2_smooth_ae
    (hηone : ∀ x ∈ tsupport (ρ : M → ℝ), η x=1)
    (α : SmoothRealOneForm (I := I) (M := M)) :
    globalNativeOneL2 Q a b ρ η hρa hρb hη hχ hχc hχa V
      (smoothEmbedding I (riemannianVolumeMeasure I M g) (Q.fromRealForm α)) =ᵐ[volume]
      (fun y => χ y * coordinateForm a
        (DifferentialForm.ofCotangent (fun x => (ρ • α) x) (ρ • α).contMDiff)
          (toEuclidean.symm y) ![V]) := by
  have he := globalNativeOneL2_ae Q a b ρ η hρa hρb hη hχ hχc hχa V
    (smoothEmbedding I (riemannianVolumeMeasure I M g) (Q.fromRealForm α))
  have hs := (chartCoordinates_memLp I a b ρ.contMDiff hρa hρb (Q.fromRealForm α)).coeFn_toLp
  filter_upwards [he,hs] with y hy hy'
  rw [hy,chartL2_smoothEmbedding I g a b ρ.contMDiff hρa hρb]
  change nativeCoefficient a (cutoffFrameForm Q b η hη) χ V y
    ((chartCoordinates_memLp I a b ρ.contMDiff hρa hρb (Q.fromRealForm α)).toLp _ y) = _
  rw [hy']
  exact congrFun (nativeCoefficient_actual_cutoff Q a b ρ η hρb hη hηone hχa α V) y

/-- If the genuine buffer is one on the native support, the native representative
is that of the GLOBAL smooth one-form itself, with no original partition factor. -/
theorem globalNativeOneL2_unbuffered_smooth_ae
    (hηone : ∀ x ∈ tsupport (ρ : M → ℝ), η x=1)
    (hρone : ∀ y ∈ tsupport χ, ρ ((extChartAt I a).symm (toEuclidean.symm y))=1)
    (α : SmoothRealOneForm (I := I) (M := M)) :
    globalNativeOneL2 Q a b ρ η hρa hρb hη hχ hχc hχa V
      (smoothEmbedding I (riemannianVolumeMeasure I M g) (Q.fromRealForm α)) =ᵐ[volume]
      (fun y => χ y * coordinateForm a
        (DifferentialForm.ofCotangent (fun x => α x) α.contMDiff) (toEuclidean.symm y) ![V]) := by
  filter_upwards [globalNativeOneL2_smooth_ae Q a b ρ η hρa hρb hη hχ hχc hχa V hηone α]
    with y hy
  rw [hy,coordinateForm_ofCotangent_apply,coordinateForm_ofCotangent_apply]
  by_cases h : y ∈ tsupport χ
  · change χ y * (ρ ((extChartAt I a).symm (toEuclidean.symm y)) * _) = _
    rw [hρone y h,one_mul]
    rfl
  · rw [image_eq_zero_of_notMem_tsupport h,zero_mul,zero_mul]
end IndexTheory.Index.ActualGlobalNativeOneL24
#print axioms IndexTheory.Index.ActualGlobalNativeOneL24.globalNativeOneL2_unbuffered_smooth_ae
#lint- only unusedArguments simpNF synTaut
