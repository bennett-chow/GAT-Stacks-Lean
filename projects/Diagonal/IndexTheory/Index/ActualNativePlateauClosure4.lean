import IndexTheory.Index.ActualGlobalSmoothCurlPairing4
import IndexTheory.Index.ActualNativeCommonPatch4
import IndexTheory.Index.ActualOriginalH1NativeL24
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualNativePlateauClosure4
open ActualGlobalSmoothCurlPairing4 ActualNativeCommonPatch4 NativeL2TestPairing
open ActualNativeScalarRegularity4 HermitianSectionL2 Spin4.VariationWeitzenbock4
open ActualOriginalH1NativeL24
open ActualOriginalH1NativeWeak4 RealCoefficientL2
open ActualNativeCovectorCoefficient4 ActualCovectorH1WeakCharts4
open MetricCovectorFiniteFrame4 WeakCoefficientProduct
open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open ActualOriginalH1WeakCharts4 MetricComplexCotangent MetricCotangentH1Real
open HermitianSectionH1 HermitianSectionChartL2
open scoped Manifold ContDiff Topology ENNReal
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  {g : SmoothRiemannianMetric I M} {κ : Type*} (Q : MetricCoframeCover g κ)
  {J : Type*} [Fintype J]
  (σ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (σ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (σ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ R4))

variable (c d : M) (ρ η : C^∞⟮I,M;ℝ⟯)
  (hρa : tsupport (ρ : M → ℝ) ⊆ (chartAt H c).source)
  (hρb : tsupport (ρ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber d).baseSet)
  (hη : tsupport (η : M → ℝ) ⊆ Q.baseSet (Q.indexAt d))
  (hηone : ∀ x ∈ tsupport (ρ : M → ℝ), η x=1)
  {χ : EuStd → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
  (hχa : tsupport χ ⊆ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) c)
  (hρone : ∀ y ∈ tsupport χ, ρ ((extChartAt I c).symm (toEuclidean.symm y))=1)
private local instance : IsBoundedSMul ℝ (realH1Subspace Q σ a b ha hb) :=
  IsBoundedSMul.of_norm_smul_le (fun c u => by
    change ‖(c : ℂ) • u.1‖ ≤ ‖c‖ * ‖u.1‖
    simpa only [Complex.norm_real] using norm_smul_le (c : ℂ) u.1)

include hηone hρone in
/-- A genuine native plateau removes its actual outer-cutoff commutator when
paired with a test supported there. The proof uses original smooth density,
not a pointwise representative or additional regularity of the H1 input. -/
theorem actual_outer_test_pair_zero
    (u : realH1Subspace Q σ a b ha hb) (i : Fin (Module.finrank ℝ R4)) (V : R4)
    {φ : EuStd → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hχone : ∀ᶠ y in 𝓝ˢ (tsupport φ), χ y=1) :
    Inner.inner ℝ (globalNativeOuterL2 g Q c d ρ η hρa hρb hη hχ hχc hχa i V
      (realInclusion Q σ a b ha hb u).1) (testL2 φ hφ hφc) = 0 := by
  let O := globalNativeOuterL2 g Q c d ρ η hρa hρb hη hχ hχc hχa i V
  let F : realH1Subspace Q σ a b ha hb → ℝ := fun v =>
    Inner.inner ℝ (O (realInclusion Q σ a b ha hb v).1) (testL2 φ hφ hφc)
  have hc : Continuous F :=
    (O.continuous.comp (continuous_subtype_val.comp (realInclusion Q σ a b ha hb).continuous)).inner continuous_const
  have hs (α : SmoothRealOneForm (I := I) (M := M)) : F (realSmoothH1 Q σ a b ha hb α)=0 := by
    have he := globalNativeOuterL2_smooth_ae g Q c d ρ η hρa hρb hη hηone hχ hχc hχa hρone i V α
    have hi := inner_eq_integral_of_ae _ _ _ _ he (testL2_ae φ hφ hφc)
    change Inner.inner ℝ (globalNativeOuterL2 g Q c d ρ η hρa hρb hη hχ hχc hχa i V
      (smoothEmbedding I (riemannianVolumeMeasure I M g) (Q.fromRealForm α))) (testL2 φ hφ hφc) = 0
    rw [hi]
    apply integral_eq_zero_of_ae
    apply Eventually.of_forall
    intro y
    by_cases hy : y ∈ tsupport φ
    · simp only [nativeScalar,fderiv_zero_on_plateau hχone y hy,_root_.zero_apply,zero_mul,Pi.zero_apply]
    · simp only [image_eq_zero_of_notMem_tsupport hy,mul_zero,Pi.zero_apply]
  exact congrFun ((denseRange_realSmoothH1 Q σ a b ha hb).equalizer hc continuous_const (funext hs)) u
end IndexTheory.Index.ActualNativePlateauClosure4
#print axioms IndexTheory.Index.ActualNativePlateauClosure4.actual_outer_test_pair_zero
#lint- only unusedArguments simpNF synTaut
