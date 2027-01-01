import IndexTheory.Index.ActualGlobalSmoothCurlPairing4
import IndexTheory.Index.ActualNativeCommonPatch4
import IndexTheory.Index.ActualOriginalH1NativeL24
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualNativePairingChoice4
open ActualGlobalNativeOneL24 ActualGlobalSmoothCurlPairing4 ActualNativeCommonPatch4 NativeL2TestPairing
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

variable (d₂ : M) (ρ₂ η₂ : C^∞⟮I,M;ℝ⟯)
  (hρ₂a : tsupport (ρ₂ : M → ℝ) ⊆ (chartAt H c).source)
  (hρ₂b : tsupport (ρ₂ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber d₂).baseSet)
  (hη₂ : tsupport (η₂ : M → ℝ) ⊆ Q.baseSet (Q.indexAt d₂))
  (hη₂one : ∀ x ∈ tsupport (ρ₂ : M → ℝ), η₂ x=1)
  {χ₂ : EuStd → ℝ} (hχ₂ : ContDiff ℝ ∞ χ₂) (hχ₂c : HasCompactSupport χ₂)
  (hχ₂a : tsupport χ₂ ⊆ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) c)
  (hρ₂one : ∀ y ∈ tsupport χ₂, ρ₂ ((extChartAt I c).symm (toEuclidean.symm y))=1)

include hηone hρone hη₂one hρ₂one in
/-- Original H1 native distribution pairings are independent of the actual
coframe centers and scalar buffers. The two native cutoffs need only agree on
the test support. All operators still carry their original chart densities. -/
theorem actual_native_test_pair_eq
    (u : realH1Subspace Q σ a b ha hb) (V : R4)
    {φ : EuStd → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hχeq : ∀ y ∈ tsupport φ, χ y=χ₂ y) :
    Inner.inner ℝ (globalNativeOneL2 Q c d ρ η hρa hρb hη hχ hχc hχa V
      (realInclusion Q σ a b ha hb u).1) (testL2 φ hφ hφc) =
    Inner.inner ℝ (globalNativeOneL2 Q c d₂ ρ₂ η₂ hρ₂a hρ₂b hη₂ hχ₂ hχ₂c hχ₂a V
      (realInclusion Q σ a b ha hb u).1) (testL2 φ hφ hφc) := by
  let N₁ := globalNativeOneL2 Q c d ρ η hρa hρb hη hχ hχc hχa V
  let N₂ := globalNativeOneL2 Q c d₂ ρ₂ η₂ hρ₂a hρ₂b hη₂ hχ₂ hχ₂c hχ₂a V
  let F₁ : realH1Subspace Q σ a b ha hb → ℝ := fun v =>
    Inner.inner ℝ (N₁ (realInclusion Q σ a b ha hb v).1) (testL2 φ hφ hφc)
  let F₂ : realH1Subspace Q σ a b ha hb → ℝ := fun v =>
    Inner.inner ℝ (N₂ (realInclusion Q σ a b ha hb v).1) (testL2 φ hφ hφc)
  have hc₁ : Continuous F₁ :=
    (N₁.continuous.comp (continuous_subtype_val.comp (realInclusion Q σ a b ha hb).continuous)).inner continuous_const
  have hc₂ : Continuous F₂ :=
    (N₂.continuous.comp (continuous_subtype_val.comp (realInclusion Q σ a b ha hb).continuous)).inner continuous_const
  have hs (α : SmoothRealOneForm (I := I) (M := M)) :
      F₁ (realSmoothH1 Q σ a b ha hb α)=F₂ (realSmoothH1 Q σ a b ha hb α) := by
    have he₁ := globalNativeOneL2_unbuffered_smooth_ae Q c d ρ η hρa hρb hη hχ hχc hχa V hηone hρone α
    have he₂ := globalNativeOneL2_unbuffered_smooth_ae Q c d₂ ρ₂ η₂ hρ₂a hρ₂b hη₂ hχ₂ hχ₂c hχ₂a V hη₂one hρ₂one α
    have hi₁ := inner_eq_integral_of_ae _ _ _ _ he₁ (testL2_ae φ hφ hφc)
    have hi₂ := inner_eq_integral_of_ae _ _ _ _ he₂ (testL2_ae φ hφ hφc)
    change Inner.inner ℝ (globalNativeOneL2 Q c d ρ η hρa hρb hη hχ hχc hχa V
      (smoothEmbedding I (riemannianVolumeMeasure I M g) (Q.fromRealForm α))) (testL2 φ hφ hφc) =
      Inner.inner ℝ (globalNativeOneL2 Q c d₂ ρ₂ η₂ hρ₂a hρ₂b hη₂ hχ₂ hχ₂c hχ₂a V
      (smoothEmbedding I (riemannianVolumeMeasure I M g) (Q.fromRealForm α))) (testL2 φ hφ hφc)
    rw [hi₁,hi₂]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro y
    dsimp only
    by_cases hy : y ∈ tsupport φ
    · rw [hχeq y hy]
    · rw [image_eq_zero_of_notMem_tsupport hy,mul_zero,mul_zero]
  exact congrFun ((denseRange_realSmoothH1 Q σ a b ha hb).equalizer hc₁ hc₂ (funext hs)) u
end IndexTheory.Index.ActualNativePairingChoice4
#print axioms IndexTheory.Index.ActualNativePairingChoice4.actual_native_test_pair_eq
#lint- only unusedArguments simpNF synTaut
