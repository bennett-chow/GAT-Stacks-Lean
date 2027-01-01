import IndexTheory.Analysis.InteriorParametrixStar

noncomputable section

open Set Filter Bundle Manifold DifferentialGeometry MeasureTheory
open scoped Manifold ContDiff Topology

namespace IndexTheory

section DiracSquare

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- `δ₁ δ₂ = 0`. -/
theorem metricCodifferentialOneForm_comp_two (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (o : ManifoldOrientation 𝓘(ℝ, E) M 4) (β : DifferentialForm 𝓘(ℝ, E) M 2) :
    metricCodifferentialOneForm g o (metricCodifferentialTwoForm g o β) = 0 := by
  rw [metricCodifferentialOneForm_apply, metricCodifferentialTwoForm_apply, map_neg,
    metricHodgeStarOneForm_threeForm, neg_neg, DifferentialForm.exteriorDerivative_sq, map_zero,
    neg_zero]

/-- `δ₃ δ₄ = 0`. -/
theorem metricCodifferentialThreeForm_comp_four (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (o : ManifoldOrientation 𝓘(ℝ, E) M 4) (w : DifferentialForm 𝓘(ℝ, E) M 4) :
    metricCodifferentialThreeForm g o (metricCodifferentialFourForm g o w) = 0 := by
  rw [metricCodifferentialThreeForm_apply, metricCodifferentialFourForm_apply, map_neg,
    metricHodgeStarThreeForm_oneForm, neg_neg, DifferentialForm.exteriorDerivative_sq, map_zero,
    neg_zero]

/-- **`D² = Δ` degree by degree** on 5-tuples of forms: `(D²φ)_k = Δ_k φ_k`. -/
theorem dirac_dirac_apply (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (o : ManifoldOrientation 𝓘(ℝ, E) M 4)
    (φ : DifferentialForm 𝓘(ℝ, E) M 0 × DifferentialForm 𝓘(ℝ, E) M 1 ×
      DifferentialForm 𝓘(ℝ, E) M 2 × DifferentialForm 𝓘(ℝ, E) M 3 ×
      DifferentialForm 𝓘(ℝ, E) M 4) :
    (signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac φ) =
      (metricHodgeLaplacianZeroForm g o φ.1, metricHodgeLaplacianOneForm g o φ.2.1,
        metricHodgeLaplacianTwoForm g o φ.2.2.1, metricHodgeLaplacianThreeForm g o φ.2.2.2.1,
        metricHodgeLaplacianFourForm g o φ.2.2.2.2) := by
  obtain ⟨a, b, c, e, f⟩ := φ
  rw [signatureComplex4_dirac_apply, signatureComplex4_dirac_apply]
  simp only [map_add, DifferentialForm.exteriorDerivative_add,
    DifferentialForm.exteriorDerivative_sq, zero_add, add_zero,
    metricCodifferentialOneForm_comp_two, metricCodifferentialTwoForm_threeForm,
    metricCodifferentialThreeForm_comp_four]
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl)))
  · show _ = DifferentialForm.exteriorDerivative (metricCodifferentialOneForm g o b) +
      metricCodifferentialTwoForm g o (DifferentialForm.exteriorDerivative b)
    rfl
  · show _ = DifferentialForm.exteriorDerivative (metricCodifferentialTwoForm g o c) +
      metricCodifferentialThreeForm g o (DifferentialForm.exteriorDerivative c)
    rfl
  · show _ = DifferentialForm.exteriorDerivative (metricCodifferentialThreeForm g o e) +
      metricCodifferentialFourForm g o (DifferentialForm.exteriorDerivative e)
    rfl

/-- `D²` commutes with `τ`. -/
theorem dirac_dirac_tau (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (o : ManifoldOrientation 𝓘(ℝ, E) M 4)
    (φ : DifferentialForm 𝓘(ℝ, E) M 0 × DifferentialForm 𝓘(ℝ, E) M 1 ×
      DifferentialForm 𝓘(ℝ, E) M 2 × DifferentialForm 𝓘(ℝ, E) M 3 ×
      DifferentialForm 𝓘(ℝ, E) M 4) :
    (signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac ((signatureComplex4 g o).tau φ)) =
      (signatureComplex4 g o).tau
        ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac φ)) := by
  rw [StarComplex4.Data.dirac_tau, map_neg, StarComplex4.Data.dirac_tau, neg_neg]

/-- **Single-degree tuples**: `D²` of `ψ` placed in degree `k` is `Δ_k ψ` in degree `k`. -/
theorem dirac_dirac_single_two (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (o : ManifoldOrientation 𝓘(ℝ, E) M 4) (ψ : DifferentialForm 𝓘(ℝ, E) M 2) :
    (signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac (0, 0, ψ, 0, 0)) =
      (0, 0, metricHodgeLaplacianTwoForm g o ψ, 0, 0) := by
  rw [dirac_dirac_apply]
  simp only [map_zero]

end DiracSquare

end IndexTheory

end
