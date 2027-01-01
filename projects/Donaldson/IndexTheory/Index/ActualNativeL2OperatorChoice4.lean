import IndexTheory.Index.ActualGlobalSmoothCurlPairing4
import IndexTheory.Index.ActualNativeCommonPatch4
import IndexTheory.Index.ActualOriginalH1NativeL24
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualNativeL2OperatorChoice4
open MetricCotangentL2Real ActualGlobalNativeOneL24 ActualGlobalSmoothCurlPairing4 ActualNativeCommonPatch4 NativeL2TestPairing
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
variable (d₂ : M) (ρ₂ η₂ : C^∞⟮I,M;ℝ⟯)
  (hρ₂a : tsupport (ρ₂ : M → ℝ) ⊆ (chartAt H c).source)
  (hρ₂b : tsupport (ρ₂ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber d₂).baseSet)
  (hη₂ : tsupport (η₂ : M → ℝ) ⊆ Q.baseSet (Q.indexAt d₂))
  (hη₂one : ∀ x ∈ tsupport (ρ₂ : M → ℝ), η₂ x=1)
  {χ₂ : EuStd → ℝ} (hχ₂ : ContDiff ℝ ∞ χ₂) (hχ₂c : HasCompactSupport χ₂)
  (hχ₂a : tsupport χ₂ ⊆ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) c)
  (hρ₂one : ∀ y ∈ tsupport χ₂, ρ₂ ((extChartAt I c).symm (toEuclidean.symm y))=1)

include hηone hρone hη₂one hρ₂one in
/-- The actual fixed-chart native L2 value is independent of valid coframe
centers and buffers, on the ORIGINAL inherited real L2 carrier. Equal native
cutoffs give equality in the genuine Euclidean L2 space, not only test pairings. -/
theorem actual_native_L2_eq_of_cutoff_eq
    (u : realSubspace Q) (V : R4) (hχeq : χ=χ₂) :
    globalNativeOneL2 Q c d ρ η hρa hρb hη hχ hχc hχa V u.1 =
    globalNativeOneL2 Q c d₂ ρ₂ η₂ hρ₂a hρ₂b hη₂ hχ₂ hχ₂c hχ₂a V u.1 := by
  let N₁ := globalNativeOneL2 Q c d ρ η hρa hρb hη hχ hχc hχa V
  let N₂ := globalNativeOneL2 Q c d₂ ρ₂ η₂ hρ₂a hρ₂b hη₂ hχ₂ hχ₂c hχ₂a V
  let F₁ : realSubspace Q → Lp ℝ 2 (volume : Measure EuStd) := fun v => N₁ v.1
  let F₂ : realSubspace Q → Lp ℝ 2 (volume : Measure EuStd) := fun v => N₂ v.1
  have hc₁ : Continuous F₁ := N₁.continuous.comp continuous_subtype_val
  have hc₂ : Continuous F₂ := N₂.continuous.comp continuous_subtype_val
  have hs (α : SmoothRealOneForm (I := I) (M := M)) :
      F₁ (realSmoothEmbedding Q α)=F₂ (realSmoothEmbedding Q α) := by
    have he₁ := globalNativeOneL2_unbuffered_smooth_ae Q c d ρ η hρa hρb hη hχ hχc hχa V hηone hρone α
    have he₂ := globalNativeOneL2_unbuffered_smooth_ae Q c d₂ ρ₂ η₂ hρ₂a hρ₂b hη₂ hχ₂ hχ₂c hχ₂a V hη₂one hρ₂one α
    change globalNativeOneL2 Q c d ρ η hρa hρb hη hχ hχc hχa V
      (smoothEmbedding I (riemannianVolumeMeasure I M g) (Q.fromRealForm α)) =
      globalNativeOneL2 Q c d₂ ρ₂ η₂ hρ₂a hρ₂b hη₂ hχ₂ hχ₂c hχ₂a V
      (smoothEmbedding I (riemannianVolumeMeasure I M g) (Q.fromRealForm α))
    apply Lp.ext
    filter_upwards [he₁,he₂] with y hy hz
    exact hy.trans ((congrArg (fun r : ℝ => r *
      ActualExteriorChart4.coordinateForm c (DifferentialForm.ofCotangent (fun x => α x) α.contMDiff)
        (toEuclidean.symm y) ![V]) (congrFun hχeq y)).trans hz.symm)
  exact congrFun ((denseRange_realSmoothEmbedding Q).equalizer hc₁ hc₂ (funext hs)) u
end IndexTheory.Index.ActualNativeL2OperatorChoice4
#print axioms IndexTheory.Index.ActualNativeL2OperatorChoice4.actual_native_L2_eq_of_cutoff_eq
#lint- only unusedArguments simpNF synTaut
