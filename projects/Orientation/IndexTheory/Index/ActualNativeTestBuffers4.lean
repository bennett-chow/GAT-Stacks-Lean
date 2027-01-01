import IndexTheory.Index.ActualNativeCommonPatch4
import IndexTheory.Index.ActualNativePhysicalBuffer4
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
namespace IndexTheory.Index.ActualNativeTestBuffers4
open ActualNativeCommonPatch4 ActualNativePhysicalBuffer4 MetricCovectorFiniteFrame4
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
variable [SigmaCompactSpace M]
  {κ : Type*} (Q : MetricCoframeCover g κ)
private local instance inputRealNS : NormedSpace ℝ
    (L2Space (F := C4) (V := Q.complexCore.Fiber) I (riemannianVolumeMeasure I M g)) :=
  NormedSpace.restrictScalars ℝ ℂ _
/-- Actual independent one-form and two-form buffers and a common native plateau are
constructed together from a compact test support in the genuine common patch. -/
theorem exists_actual_native_test_buffers
    (a b₁ b₂ : M) {φ : EuStd → ℝ} (hφc : HasCompactSupport φ)
    (hφa : tsupport φ ⊆ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) a)
    (hφQ : ∀ y ∈ tsupport φ, (extChartAt I a).symm (toEuclidean.symm y) ∈ Q.baseSet (Q.indexAt b₁))
    (hφC : ∀ y ∈ tsupport φ, (extChartAt I a).symm (toEuclidean.symm y) ∈ C.baseSet (C.indexAt b₂))
    (U V : R4) :
    ∃ (χ : EuStd → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
      (hχa : tsupport χ ⊆ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) a)
      (hχb : ∀ y ∈ tsupport χ, (extChartAt I a).symm (toEuclidean.symm y) ∈ C.baseSet (C.indexAt b₂))
      (ρ₁ η ρ₂ : C^∞⟮I,M;ℝ⟯)
      (hρ₁a : tsupport (ρ₁ : M → ℝ) ⊆ (chartAt H a).source)
      (hρ₁b : tsupport (ρ₁ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber b₁).baseSet)
      (hη : tsupport (η : M → ℝ) ⊆ Q.baseSet (Q.indexAt b₁))
      (hρ₂a : tsupport (ρ₂ : M → ℝ) ⊆ (chartAt H a).source)
      (hρ₂b : tsupport (ρ₂ : M → ℝ) ⊆ (trivializationAt C6 (complexCore C).Fiber b₂).baseSet),
      (∀ x ∈ tsupport (ρ₁ : M → ℝ), η x=1) ∧
      (∀ᶠ y in 𝓝ˢ (tsupport φ), χ y=1) ∧
      (∀ y ∈ tsupport φ, fderiv ℝ χ y=0) ∧
      (∀ y ∈ tsupport χ, ρ₁ ((extChartAt I a).symm (toEuclidean.symm y))=1) ∧
      (∀ y ∈ tsupport χ, ρ₂ ((extChartAt I a).symm (toEuclidean.symm y))=1) ∧
      Continuous (globalNativeOneL2 Q a b₁ ρ₁ η hρ₁a hρ₁b hη hχ hχc hχa V) ∧
      Continuous (physicalNativeL2 C g q hq a b₂ ρ₂ hρ₂a hρ₂b hχ hχc hχa hχb U V) := by
  obtain ⟨χ,hχ,hχc,hχa,hχS,hχone,_⟩ := exists_native_common_patch_cutoff a
    (Q.baseSet (Q.indexAt b₁) ∩ C.baseSet (C.indexAt b₂))
    ((Q.isOpen_baseSet _).inter (C.isOpen_baseSet _)) hφc.isCompact hφa
    (fun y hy => ⟨hφQ y hy,hφC y hy⟩)
  have hχQ := fun y hy => (hχS y hy).1
  have hχb := fun y hy => (hχS y hy).2
  obtain ⟨ρ₁,hρ₁a,hρ₁b,hρ₁one,_⟩ := exists_actual_native_physical_buffer
    (F := C4) (V := Q.complexCore.Fiber) a b₁ hχc hχa hχQ
  obtain ⟨η,hη,hηone⟩ := exists_outer_cutoff Q b₁ ρ₁ hρ₁b
  obtain ⟨ρ₂,hρ₂a,hρ₂b,hρ₂one,_⟩ := exists_actual_native_physical_buffer
    (F := C6) (V := (complexCore C).Fiber) a b₂ hχc hχa hχb
  exact ⟨χ,hχ,hχc,hχa,hχb,ρ₁,η,ρ₂,hρ₁a,hρ₁b,hη,hρ₂a,hρ₂b,
    hηone,hχone,fun y hy => fderiv_zero_on_plateau hχone y hy,hρ₁one,hρ₂one,
    (globalNativeOneL2 Q a b₁ ρ₁ η hρ₁a hρ₁b hη hχ hχc hχa V).continuous,
    (physicalNativeL2 C g q hq a b₂ ρ₂ hρ₂a hρ₂b hχ hχc hχa hχb U V).continuous⟩
end IndexTheory.Index.ActualNativeTestBuffers4
#print axioms IndexTheory.Index.ActualNativeTestBuffers4.exists_actual_native_test_buffers
#lint- only unusedArguments simpNF synTaut
