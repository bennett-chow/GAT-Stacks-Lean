import IndexTheory.Index.NativeL2TestSeparation
import IndexTheory.Index.ActualGlobalNativeWeakCurl4
import IndexTheory.Index.ActualGlobalSmoothCurlPairing4
import IndexTheory.Index.FullExteriorOnOriginalH1
import IndexTheory.Index.ActualCoulombH1WeakClosure4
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
namespace IndexTheory.Index.ActualNativePhysicalTestCriterion4
open ActualGlobalNativeWeakCurl4 NativeL2TestSeparation
open ActualGlobalSmoothCurlPairing4 MetricCotangentH1Real FullExteriorOnOriginalH1 ActualCoulombH1Kernel4 ActualCoulombH1WeakClosure4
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

variable [SigmaCompactSpace M] {J : Type*} [Fintype J]
  (σ : SmoothPartitionOfUnity J I M Set.univ) (a₀ b₀ : J → M)
  (ha₀ : ∀ j, tsupport (σ j) ⊆ (chartAt H (a₀ j)).source)
  (hb₀ : ∀ j, tsupport (σ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b₀ j)).baseSet)
private local instance : IsBoundedSMul ℝ (realH1Subspace Q σ a₀ b₀ ha₀ hb₀) :=
  IsBoundedSMul.of_norm_smul_le (fun c u => by
    change ‖(c : ℂ) • u.1‖ ≤ ‖c‖ * ‖u.1‖
    simpa only [Complex.norm_real] using norm_smul_le (c : ℂ) u.1)
private theorem dense_zero {S X : Type*} [TopologicalSpace X]
    (e : S → X) (he : DenseRange e) (F : X → ℝ) (hF : Continuous F)
    (h : ∀ s, F (e s)=0) (x : X) : F x=0 :=
  congrFun (he.equalizer hF continuous_const (funext h)) x

include hηone hρ₁one hρ₂one in
/-- Zero of the actual physical native L2 component is equivalent to its
corrected native weak tests. Both outer cutoff derivatives remain explicit.
This local criterion does not assert a global gluing or Hodge theorem. -/
theorem actual_physical_native_zero_iff_corrected_tests
    (u : realH1Subspace Q σ a₀ b₀ ha₀ hb₀)
    (i k : Fin (Module.finrank ℝ R4)) :
    physicalNativeL2 C g q hq a b₂ ρ₂ hρ₂a hρ₂b hχ hχc hχa hχb
      (toEuclidean.symm (EuclideanSpace.single i 1)) (toEuclidean.symm (EuclideanSpace.single k 1))
      (fullExterior1 C g q hm hq Q σ a₀ b₀ ha₀ hb₀ u)=0 ↔
    ∀ (φ : EuStd → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ),
    Inner.inner ℝ (globalNativeOneL2 Q a b₁ ρ₁ η hρ₁a hρ₁b hη hχ hχc hχa
      (toEuclidean.symm (EuclideanSpace.single k 1))
      (realInclusion Q σ a₀ b₀ ha₀ hb₀ u).1) (partialTestL2 φ hφ hφc i) -
    Inner.inner ℝ (globalNativeOneL2 Q a b₁ ρ₁ η hρ₁a hρ₁b hη hχ hχc hχa
      (toEuclidean.symm (EuclideanSpace.single i 1))
      (realInclusion Q σ a₀ b₀ ha₀ hb₀ u).1) (partialTestL2 φ hφ hφc k) +
    Inner.inner ℝ (globalNativeOuterL2 g Q a b₁ ρ₁ η hρ₁a hρ₁b hη hχ hχc hχa i
      (toEuclidean.symm (EuclideanSpace.single k 1))
      (realInclusion Q σ a₀ b₀ ha₀ hb₀ u).1) (testL2 φ hφ hφc) -
    Inner.inner ℝ (globalNativeOuterL2 g Q a b₁ ρ₁ η hρ₁a hρ₁b hη hχ hχc hχa k
      (toEuclidean.symm (EuclideanSpace.single i 1))
      (realInclusion Q σ a₀ b₀ ha₀ hb₀ u).1) (testL2 φ hφ hφc) = 0 := by
  have he := eq_zero_iff_all_test_pairings
    (physicalNativeL2 C g q hq a b₂ ρ₂ hρ₂a hρ₂b hχ hχc hχa hχb
      (toEuclidean.symm (EuclideanSpace.single i 1)) (toEuclidean.symm (EuclideanSpace.single k 1))
      (fullExterior1 C g q hm hq Q σ a₀ b₀ ha₀ hb₀ u))
  apply he.trans
  constructor
  · intro hz φ hφ hφc
    have hw := actual_global_native_weak_curl C g q hm hq Q a b₁ b₂ ρ₁ η ρ₂
      hρ₁a hρ₁b hη hηone hρ₂a hρ₂b hχ hχc hχa hχb hρ₁one hρ₂one
      σ a₀ b₀ ha₀ hb₀ u i k hφ hφc
    have ht := hz φ hφ hφc
    linarith only [hw,ht]
  · intro hz φ hφ hφc
    have hw := actual_global_native_weak_curl C g q hm hq Q a b₁ b₂ ρ₁ η ρ₂
      hρ₁a hρ₁b hη hηone hρ₂a hρ₂b hχ hχc hχa hχb hρ₁one hρ₂one
      σ a₀ b₀ ha₀ hb₀ u i k hφ hφc
    have ht := hz φ hφ hφc
    linarith only [hw,ht]
end IndexTheory.Index.ActualNativePhysicalTestCriterion4
#print axioms IndexTheory.Index.ActualNativePhysicalTestCriterion4.actual_physical_native_zero_iff_corrected_tests
#lint- only unusedArguments simpNF synTaut
