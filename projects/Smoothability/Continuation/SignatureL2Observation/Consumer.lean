import Continuation.SignatureL2Observation.All

/-! The original resolvent tested against local scalar multiples of a smooth tensor. -/
noncomputable section
open Bundle Set TopologicalSpace MeasureTheory TauCeti DifferentialGeometry
open DifferentialGeometry.TensorMetric DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral.Test

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE
variable (g : SmoothRiemannianMetric I M) {k : ℕ} (B : Tensor0SField ∞ k (I := I) (M := M))
  (a : M) {K : Set M} (hK : IsCompact K)
  (ha : K ⊆ (trivializationAt E (TangentSpace I) a).baseSet)
  (Ω : Opens E) (hΩ : (Ω : Set E) ⊆ (extChartAt I a) '' K)


example [BoundarylessManifold I M] (f : TensorL2 0 k g)
    (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
    (hs : tsupport ψ ⊆ (extChartAt I a).source ∩ (extChartAt I a) ⁻¹' (Ω : Set E)) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    inner ℝ (tensorResolventL2 g 0 k f) (SmoothCcTensor.toL2
      (smoothCovariantFieldToTensor g k (roughScalarTestForcing g ψ hψ B))) =
      ∫ y in (Ω : Set E), chartVolumeDensity (I := I) a ((extChartAt I a).symm y) *
        ψ ((extChartAt I a).symm y) * tensorL2ChartObservation g B a hK ha Ω hΩ f y
        ∂(Module.finBasis ℝ E).addHaar := by
  exact (tensorResolventL2_inner_scalar_test g f ψ hψ B).trans
    (tensorL2_inner_scalar_test_eq_chartIntegral g B a hK ha Ω hΩ ψ hψ hs f).2

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral.Test
