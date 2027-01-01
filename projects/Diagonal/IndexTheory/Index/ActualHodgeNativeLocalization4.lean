import IndexTheory.Index.ActualNativeTestBuffers4
import IndexTheory.Index.ActualNativeKernelClosedTests4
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
namespace IndexTheory.Index.ActualHodgeNativeLocalization4
open ActualNativeTestBuffers4 ActualNativeKernelClosedTests4 MetricCotangentH1Real MetricCotangentL2Real
open ActualCoulombH1Kernel4 ActualCoulombH1WeakClosure4 ActualGlobalSmoothCurlPairing4 NativeL2TestPairing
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
variable [BoundarylessManifold I M] [SigmaCompactSpace M]
  {κ : Type*} (Q : MetricCoframeCover g κ)
private local instance inputRealNS : NormedSpace ℝ
    (L2Space (F := C4) (V := Q.complexCore.Fiber) I (riemannianVolumeMeasure I M g)) :=
  NormedSpace.restrictScalars ℝ ℂ _
variable {J : Type*} [Fintype J]
  (σ : SmoothPartitionOfUnity J I M Set.univ) (a₀ b₀ : J → M)
  (ha₀ : ∀ j, tsupport (σ j) ⊆ (chartAt H (a₀ j)).source)
  (hb₀ : ∀ j, tsupport (σ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b₀ j)).baseSet)
private local instance : IsBoundedSMul ℝ (realH1Subspace Q σ a₀ b₀ ha₀ hb₀) :=
  IsBoundedSMul.of_norm_smul_le (fun c u => by
    change ‖(c : ℂ) • u.1‖ ≤ ‖c‖ * ‖u.1‖
    simpa only [Complex.norm_real] using norm_smul_le (c : ℂ) u.1)

/-- Fully constructed analytic Hodge localization for the SAME original
Coulomb-kernel one-form. The native cutoff and independent geometric buffers
are produced from the actual compact test support in the common frame patch.
The result is genuine native weak closedness and weak co-closedness, with no
assumed Hodge theorem, exactness, smooth representative, or kernel vanishing. -/
theorem exists_actual_Hodge_native_localization
    (u : realH1Subspace Q σ a₀ b₀ ha₀ hb₀)
    (hu : coulomb1 C g q hm hq Q σ a₀ b₀ ha₀ hb₀ u = 0)
    (a b₁ b₂ : M) {φ : EuStd → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφa : tsupport φ ⊆ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) a)
    (hφQ : ∀ y ∈ tsupport φ, (extChartAt I a).symm (toEuclidean.symm y) ∈ Q.baseSet (Q.indexAt b₁))
    (hφC : ∀ y ∈ tsupport φ, (extChartAt I a).symm (toEuclidean.symm y) ∈ C.baseSet (C.indexAt b₂))
    (i k : Fin (Module.finrank ℝ R4)) :
    ∃ (χ : EuStd → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
      (hχa : tsupport χ ⊆ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) a)
      (ρ η : C^∞⟮I,M;ℝ⟯)
      (hρa : tsupport (ρ : M → ℝ) ⊆ (chartAt H a).source)
      (hρb : tsupport (ρ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber b₁).baseSet)
      (hη : tsupport (η : M → ℝ) ⊆ Q.baseSet (Q.indexAt b₁)),
      (∀ x ∈ tsupport (ρ : M → ℝ), η x=1) ∧
      (∀ᶠ y in 𝓝ˢ (tsupport φ), χ y=1) ∧
      (∀ y ∈ tsupport χ, ρ ((extChartAt I a).symm (toEuclidean.symm y))=1) ∧
      (Inner.inner ℝ (globalNativeOneL2 Q a b₁ ρ η hρa hρb hη hχ hχc hχa
        (toEuclidean.symm (EuclideanSpace.single k 1))
        (realInclusion Q σ a₀ b₀ ha₀ hb₀ u).1) (partialTestL2 φ hφ hφc i) -
      Inner.inner ℝ (globalNativeOneL2 Q a b₁ ρ η hρa hρb hη hχ hχc hχa
        (toEuclidean.symm (EuclideanSpace.single i 1))
        (realInclusion Q σ a₀ b₀ ha₀ hb₀ u).1) (partialTestL2 φ hφ hφc k) = 0) ∧
      (∀ f : C^∞⟮I,M;ℝ⟯,
        Inner.inner ℝ (realInclusion Q σ a₀ b₀ ha₀ hb₀ u)
          (realSmoothEmbedding Q (cutoffDifferential f.contMDiff))=0) := by
  have hbuf := exists_actual_native_test_buffers C g q hq Q a b₁ b₂ hφc hφa hφQ hφC
    (toEuclidean.symm (EuclideanSpace.single i 1)) (toEuclidean.symm (EuclideanSpace.single k 1))
  rcases hbuf with ⟨χ,hbuf⟩
  rcases hbuf with ⟨hχ,hbuf⟩
  rcases hbuf with ⟨hχc,hbuf⟩
  rcases hbuf with ⟨hχa,hbuf⟩
  rcases hbuf with ⟨hχb,hbuf⟩
  rcases hbuf with ⟨ρ₁,hbuf⟩
  rcases hbuf with ⟨η,hbuf⟩
  rcases hbuf with ⟨ρ₂,hbuf⟩
  rcases hbuf with ⟨hρ₁a,hbuf⟩
  rcases hbuf with ⟨hρ₁b,hbuf⟩
  rcases hbuf with ⟨hη,hbuf⟩
  rcases hbuf with ⟨hρ₂a,hbuf⟩
  rcases hbuf with ⟨hρ₂b,hηone,hχone,hχderiv,hρ₁one,hρ₂one,hN,hP⟩
  refine ⟨χ,hχ,hχc,hχa,ρ₁,η,hρ₁a,hρ₁b,hη,hηone,hχone,hρ₁one,?_,?_⟩
  · exact actual_Coulomb_kernel_closed_native_tests C g q hm hq Q a b₁ b₂ ρ₁ η ρ₂
      hρ₁a hρ₁b hη hηone hρ₂a hρ₂b hχ hχc hχa hχb hρ₁one hρ₂one
      σ a₀ b₀ ha₀ hb₀ u hu i k hφ hφc hχone
  · intro f
    exact actual_kernel_weak_coclosed C g q hm hq Q σ a₀ b₀ ha₀ hb₀ u hu f
end IndexTheory.Index.ActualHodgeNativeLocalization4
#print axioms IndexTheory.Index.ActualHodgeNativeLocalization4.exists_actual_Hodge_native_localization
#lint- only unusedArguments simpNF synTaut
