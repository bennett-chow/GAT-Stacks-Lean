import Continuation.SignatureRoughSpectrum.All
import Continuation.SignatureRoughCompactness.Assembly

/-! Arbitrary ordered covariant tensors admit the actual rough resolvent spectral expansion. -/
noncomputable section
open DifferentialGeometry IndexTheory.Analysis DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open scoped Manifold ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M]

example (g : SmoothRiemannianMetric I M) (k : ℕ) (f : TensorL2 0 k g) :
    ∃ b : HilbertBasis (TensorEigenIdx g 0 k) ℝ (TensorL2 0 k g),
      HasSum (fun i => b.repr f i • b i) f ∧
      ∀ i, tensorResolventL2 g 0 k (b i) = i.1.val • b i := by
  let hc := tensorResolventL2_covariant_isCompactOperator g k
  exact ⟨tensorResolventHilbertEigenbasisSigma hc,
    (tensorResolventHilbertEigenbasisSigma hc).hasSum_repr f,
    tensorResolventHilbertEigenbasisSigma_ofCompact_isEigenvector hc⟩
