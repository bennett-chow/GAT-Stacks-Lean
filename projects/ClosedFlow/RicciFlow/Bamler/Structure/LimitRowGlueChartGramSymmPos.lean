/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueCenterConstruct

/-! # The chart Gram matrices are symmetric and positive definite

Proves `LimitRowGlueChartGramSymmPosStatement` (`LimitRowGlueCenterConstruct.lean`): for a
regular chart `c`, a chart `c'` in the atlas of its carrier and `q.2 ∈ c'.target`, the chart Gram
matrix `lrstChartGram c c' q = (g'_σ(dc'⁻¹ eᵢ, dc'⁻¹ eⱼ)(c'⁻¹ z))` is symmetric and positive
definite. The metric `c.metric σ` is a Riemannian metric for every real `σ` (no junk times), and
`mfderiv c'.symm z` is injective on the chart target since `c'` is an atlas chart.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry DifferentialGeometry.Tensor.Coordinates
open Bamler Bamler.MetricFlow
open scoped Manifold ContDiff
universe u
namespace RicciFlow.Bamler.Structure

/-- The quadratic form of the Gram matrix of `B ∘ (L × L)` in a family `b` is the value of `B`
on `L (∑ xᵢ bᵢ)`. -/
theorem lrgcsp_gram_quad {V W ι : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (B : W →L[ℝ] W →L[ℝ] ℝ) (L : V →L[ℝ] W)
    (b : ι → V) (x : ι → ℝ) :
    ∑ i, ∑ j, x i * B (L (b i)) (L (b j)) * x j =
      B (L (∑ i, x i • b i)) (L (∑ j, x j • b j)) := by
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **The chart Gram matrices are metrics** (`LimitRowGlueChartGramSymmPosStatement`). -/
theorem limitRowGlueChartGramSymmPos : LimitRowGlueChartGramSymmPosStatement.{u} := by
  intro I F c c' hc' q hq
  have hinj : Function.Injective (mfderiv (𝓡 c.dim) (𝓡 c.dim) c'.symm q.2) :=
    (mdifferentiable_of_mem_atlas (I := 𝓡 c.dim) hc').symm.mfderiv_injective
      (by simpa using hq)
  refine ⟨fun i j => ?_, fun x hx => ?_⟩
  · exact (c.metric q.1).symm _ _ _
  · have hq' := lrgcsp_gram_quad ((c.metric q.1).inner (c'.symm q.2))
      (mfderiv (𝓡 c.dim) (𝓡 c.dim) c'.symm q.2)
      (chartModelBasis (EuclideanSpace ℝ (Fin c.dim))) x
    have hv : (∑ i, x i • chartModelBasis (EuclideanSpace ℝ (Fin c.dim)) i) ≠ 0 := by
      intro h0
      apply hx
      funext i
      exact Fintype.linearIndependent_iff.1
        (chartModelBasis (EuclideanSpace ℝ (Fin c.dim))).linearIndependent x h0 i
    have hLv : mfderiv (𝓡 c.dim) (𝓡 c.dim) c'.symm q.2
        (∑ i, x i • chartModelBasis (EuclideanSpace ℝ (Fin c.dim)) i) ≠ 0 := by
      intro h0
      exact hv (hinj (h0.trans (map_zero _).symm))
    have hpos := (c.metric q.1).pos (c'.symm q.2) _ hLv
    simp only [lrstChartGram, lrstChartMetricCoord]
    rw [hq']
    exact hpos

end RicciFlow.Bamler.Structure
