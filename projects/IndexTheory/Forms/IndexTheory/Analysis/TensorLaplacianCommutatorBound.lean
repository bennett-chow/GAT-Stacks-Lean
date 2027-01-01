import IndexTheory.Analysis.TensorLaplacianScalarCommutator
import IndexTheory.Analysis.TensorFirstOrderLaplacianBound

/-! # A third-order bound for an iterated scalar cutoff commutator -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2 DifferentialGeometry.TensorMetric
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Sobolev
open scoped Manifold ContDiff BigOperators

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]

/-- Applying a Laplace-type operator to its actual scalar-cutoff commutator
is controlled by tensor derivatives of orders zero through three. -/
theorem exists_laplaceType_scalar_commutator_jet_bound
    (g : SmoothRiemannianMetric I M) (s : ℕ) (χ : C^∞⟮I, M; ℝ⟯)
    (K : HomTensorRSField (E := E) (M := M) 0 s s I) :
    let L := fun S : SmoothCcTensor g 0 s =>
      homTensorRSFieldApply g 0 s s K S - rawTensorConnLapSmooth g 0 s S
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : SmoothCcTensor g 0 s) (x : M),
      riemannianFiberNormSq g 0 s x
        ((L (L (scalarSmul g 0 s χ S) - scalarSmul g 0 s χ (L S))).toSection x) ≤
      C * ∑ i ∈ Finset.range 4, riemannianFiberNormSq g 0 (s + i) x
        ((iteratedCovGrad g 0 s i S).toSection x) := by
  obtain ⟨Q₀, Q₁, hQ⟩ := exists_laplaceType_scalar_commutator_coefficients g 0 s χ
  obtain ⟨C, hC, hb⟩ := exists_laplaceType_firstOrder_tensorField_bound g s Q₀ Q₁ K
  refine ⟨C, hC, fun S x => ?_⟩
  dsimp only
  rw [hQ K S]
  exact hb S x

end IndexTheory.Analysis
