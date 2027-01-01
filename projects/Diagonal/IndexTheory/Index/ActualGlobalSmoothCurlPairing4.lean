import IndexTheory.Index.ActualSmoothNativeCurl4
import IndexTheory.Index.ActualGlobalNativeOneL24
import IndexTheory.Index.NativeL2TestPairing
import IndexTheory.Index.ActualPhysicalNativeSmooth4
import IndexTheory.Index.ActualPhysicalNativeChart4
import IndexTheory.Index.RealCoefficientL2
import IndexTheory.Index.FullExteriorFrame4
import IndexTheory.Index.HermitianSectionChartL2
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualGlobalSmoothCurlPairing4
open ActualSmoothNativeCurl4 ActualNativeScalarRegularity4 ActualGlobalNativeOneL24 NativeL2TestPairing
open ActualPhysicalNativeSmooth4 MetricComplexCotangent ActualExteriorChart4
open ActualPhysicalNativeCoefficient4 RealCoefficientL2 HermitianSectionChartL2
open ActualPhysicalNativeChart4 ActualPhysicalNativeL24
open MetricComplexTwoForm4 MetricTwoFormRange4
open DifferentialGeometry Bundle Set Filter
open Spin4 Spin4.WeakLocalization4 Spin4.VariationWeitzenbock4 SmoothDPlus4 FullExteriorFrame4
open scoped Manifold ContDiff Topology
attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))


open MeasureTheory HermitianSectionL2 DifferentialGeometry.Integral.Measure
variable [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance volumePositive : (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
  riemannianVolumeMeasure_isOpenPosMeasure g
private local instance outputRealNS : NormedSpace ℝ
    (L2Space (F := C6) (V := (complexCore C).Fiber) I (riemannianVolumeMeasure I M g)) :=
  NormedSpace.restrictScalars ℝ ℂ _


local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ R4))
variable [BoundarylessManifold I M]
  {κ : Type*} (Q : MetricCoframeCover g κ)
private local instance inputRealNS : NormedSpace ℝ
    (L2Space (F := C4) (V := Q.complexCore.Fiber) I (riemannianVolumeMeasure I M g)) :=
  NormedSpace.restrictScalars ℝ ℂ _
variable (a b₁ b₂ : M) (ρ₁ η ρ₂ : C^∞⟮I,M;ℝ⟯)
  (hρ₁a : tsupport (ρ₁ : M → ℝ) ⊆ (chartAt H a).source)
  (hρ₁b : tsupport (ρ₁ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber b₁).baseSet)
  (hη : tsupport (η : M → ℝ) ⊆ Q.baseSet (Q.indexAt b₁))
  (hηone : ∀ x ∈ tsupport (ρ₁ : M → ℝ), η x=1)
  (hρ₂a : tsupport (ρ₂ : M → ℝ) ⊆ (chartAt H a).source)
  (hρ₂b : tsupport (ρ₂ : M → ℝ) ⊆ (trivializationAt C6 (complexCore C).Fiber b₂).baseSet)
  {χ : EuStd → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
  (hχa : tsupport χ ⊆ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) a)
  (hχb : ∀ y ∈ tsupport χ, (extChartAt I a).symm (toEuclidean.symm y) ∈ C.baseSet (C.indexAt b₂))
  (hρ₁one : ∀ y ∈ tsupport χ, ρ₁ ((extChartAt I a).symm (toEuclidean.symm y))=1)
  (hρ₂one : ∀ y ∈ tsupport χ, ρ₂ ((extChartAt I a).symm (toEuclidean.symm y))=1)

/-- The actual outer native-cutoff correction on the ORIGINAL global L2
one-form, independent of the original H1 partition. -/
def globalNativeOuterL2 (i : Fin (Module.finrank ℝ R4)) (V : R4) :
    L2Space (F := C4) (V := Q.complexCore.Fiber) I (riemannianVolumeMeasure I M g) →L[ℝ]
      Lp ℝ 2 (volume : Measure EuStd) :=
  globalNativeOneL2 Q a b₁ ρ₁ η hρ₁a hρ₁b hη
    ((hχ.fderiv_right (by simp)).clm_apply contDiff_const)
    (hχc.fderiv_apply ℝ (EuclideanSpace.single i 1))
    ((tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)).trans hχa) V

omit [BoundarylessManifold I M] in
include hηone hρ₁one in
/-- Exact AE representative of the genuine outer correction for a smooth global
one-form, with its chart buffer removed only on proved native support. -/
theorem globalNativeOuterL2_smooth_ae (i : Fin (Module.finrank ℝ R4)) (V : R4)
    (α : SmoothRealOneForm (I := I) (M := M)) :
    globalNativeOuterL2 g Q a b₁ ρ₁ η hρ₁a hρ₁b hη hχ hχc hχa i V
      (smoothEmbedding I (riemannianVolumeMeasure I M g) (Q.fromRealForm α)) =ᵐ[volume]
      nativeScalar a α (fun y => fderiv ℝ χ y (EuclideanSpace.single i 1)) V :=
  globalNativeOneL2_unbuffered_smooth_ae Q a b₁ ρ₁ η hρ₁a hρ₁b hη
    ((hχ.fderiv_right (by simp)).clm_apply contDiff_const)
    (hχc.fderiv_apply ℝ (EuclideanSpace.single i 1))
    ((tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)).trans hχa) V hηone
    (fun y hy => hρ₁one y ((tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)) hy)) α

include hηone hρ₁one hρ₂one in
/-- The genuine smooth exterior test identity is an equality of bounded actual
L2 pairings, on the SAME global real one-form and physical C6 exterior. -/
theorem actual_smooth_global_native_curl_pairing
    (α : SmoothRealOneForm (I := I) (M := M))
    (i k : Fin (Module.finrank ℝ R4))
    {φ : EuStd → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    Inner.inner ℝ (globalNativeOneL2 Q a b₁ ρ₁ η hρ₁a hρ₁b hη hχ hχc hχa
      (toEuclidean.symm (EuclideanSpace.single k 1))
      (smoothEmbedding I (riemannianVolumeMeasure I M g) (Q.fromRealForm α))) (partialTestL2 φ hφ hφc i) -
    Inner.inner ℝ (globalNativeOneL2 Q a b₁ ρ₁ η hρ₁a hρ₁b hη hχ hχc hχa
      (toEuclidean.symm (EuclideanSpace.single i 1))
      (smoothEmbedding I (riemannianVolumeMeasure I M g) (Q.fromRealForm α))) (partialTestL2 φ hφ hφc k) +
    Inner.inner ℝ (physicalNativeL2 C g q hq a b₂ ρ₂ hρ₂a hρ₂b hχ hχc hχa hχb
      (toEuclidean.symm (EuclideanSpace.single i 1)) (toEuclidean.symm (EuclideanSpace.single k 1))
      (smoothEmbedding I (riemannianVolumeMeasure I M g) (fullExterior C g q hm hq α))) (testL2 φ hφ hφc) +
    Inner.inner ℝ (globalNativeOuterL2 g Q a b₁ ρ₁ η hρ₁a hρ₁b hη hχ hχc hχa i
      (toEuclidean.symm (EuclideanSpace.single k 1))
      (smoothEmbedding I (riemannianVolumeMeasure I M g) (Q.fromRealForm α))) (testL2 φ hφ hφc) -
    Inner.inner ℝ (globalNativeOuterL2 g Q a b₁ ρ₁ η hρ₁a hρ₁b hη hχ hχc hχa k
      (toEuclidean.symm (EuclideanSpace.single i 1))
      (smoothEmbedding I (riemannianVolumeMeasure I M g) (Q.fromRealForm α))) (testL2 φ hφ hφc) = 0 := by
  have hNk := globalNativeOneL2_unbuffered_smooth_ae Q a b₁ ρ₁ η hρ₁a hρ₁b hη hχ hχc hχa
    (toEuclidean.symm (EuclideanSpace.single k 1)) hηone hρ₁one α
  have hNi := globalNativeOneL2_unbuffered_smooth_ae Q a b₁ ρ₁ η hρ₁a hρ₁b hη hχ hχc hχa
    (toEuclidean.symm (EuclideanSpace.single i 1)) hηone hρ₁one α
  have hOi := globalNativeOuterL2_smooth_ae g Q a b₁ ρ₁ η hρ₁a hρ₁b hη hηone hχ hχc hχa hρ₁one i
    (toEuclidean.symm (EuclideanSpace.single k 1)) α
  have hOk := globalNativeOuterL2_smooth_ae g Q a b₁ ρ₁ η hρ₁a hρ₁b hη hηone hχ hχc hχa hρ₁one k
    (toEuclidean.symm (EuclideanSpace.single i 1)) α
  have hP := physicalNativeL2_smooth_ae C g q hm hq a b₂ ρ₂ hρ₂a hρ₂b hχ hχc hχa hχb
    (toEuclidean.symm (EuclideanSpace.single i 1)) (toEuclidean.symm (EuclideanSpace.single k 1)) α
  have hP' : physicalNativeL2 C g q hq a b₂ ρ₂ hρ₂a hρ₂b hχ hχc hχa hχb
      (toEuclidean.symm (EuclideanSpace.single i 1)) (toEuclidean.symm (EuclideanSpace.single k 1))
      (smoothEmbedding I (riemannianVolumeMeasure I M g) (fullExterior C g q hm hq α)) =ᵐ[volume]
      (fun y => χ y * realExterior α ((extChartAt I a).symm (toEuclidean.symm y))
        ![(trivializationAt R4 (TangentSpace I) a).symmL ℝ
            ((extChartAt I a).symm (toEuclidean.symm y)) (toEuclidean.symm (EuclideanSpace.single i 1)),
          (trivializationAt R4 (TangentSpace I) a).symmL ℝ
            ((extChartAt I a).symm (toEuclidean.symm y)) (toEuclidean.symm (EuclideanSpace.single k 1))]) := by
    filter_upwards [hP] with y hy
    rw [hy]
    by_cases h : y ∈ tsupport χ
    · rw [hρ₂one y h,mul_one]
    · simp only [image_eq_zero_of_notMem_tsupport h,zero_mul]
  have ht := testL2_ae φ hφ hφc
  have hIP := integrable_mul_of_ae _ _ _ _ hP' ht
  have hIOi := integrable_mul_of_ae _ _ _ _ hOi ht
  have hIOk := integrable_mul_of_ae _ _ _ _ hOk ht
  rw [inner_eq_integral_of_ae _ _ _ _ hNk (partialTestL2_ae φ hφ hφc i),
    inner_eq_integral_of_ae _ _ _ _ hNi (partialTestL2_ae φ hφ hφc k),
    inner_eq_integral_of_ae _ _ _ _ hP' ht,
    inner_eq_integral_of_ae _ _ _ _ hOi ht,
    inner_eq_integral_of_ae _ _ _ _ hOk ht]
  have hs := smooth_native_weak_curl a α hχ hχa i k hφ hφc
  simp only [add_mul,sub_mul] at hs
  have hsum := integral_sub (hIP.add hIOi) hIOk
  simp only [Pi.add_apply] at hsum
  rw [hsum,integral_add hIP hIOi] at hs
  simp only [nativeScalar] at hs ⊢
  linarith only [hs]
end IndexTheory.Index.ActualGlobalSmoothCurlPairing4
#print axioms IndexTheory.Index.ActualGlobalSmoothCurlPairing4.actual_smooth_global_native_curl_pairing
#lint- only unusedArguments simpNF synTaut
