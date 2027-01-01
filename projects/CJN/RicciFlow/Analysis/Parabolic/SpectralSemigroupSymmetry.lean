/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Analysis.Parabolic.AbstractSemigroup.Spectral.Semigroup

/-! # Symmetry of the real spectral heat semigroup -/

noncomputable section
open Set Filter Topology

namespace DifferentialGeometry.Analysis.Parabolic
variable {ι X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- The real spectral heat semigroup is symmetric for the Hilbert inner product. -/
theorem abstractSpectralSemigroup_inner (b : HilbertBasis ι ℝ X)
    {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i) (t : ℝ) (u v : X) :
    inner ℝ (abstractSpectralSemigroup b hlam t u) v =
      inner ℝ u (abstractSpectralSemigroup b hlam t v) := by
  by_cases ht : 0 ≤ t
  · calc
      inner ℝ (abstractSpectralSemigroup b hlam t u) v =
          ∑' i, inner ℝ (abstractSpectralSemigroup b hlam t u) (b i) * inner ℝ (b i) v :=
        (b.tsum_inner_mul_inner _ _).symm
      _ = ∑' i, inner ℝ u (b i) * inner ℝ (b i) (abstractSpectralSemigroup b hlam t v) := by
        apply tsum_congr
        intro i
        rw [real_inner_comm (b i) (abstractSpectralSemigroup b hlam t u), real_inner_comm (b i) u]
        simp only [← b.repr_apply_apply, abstractSpectralSemigroup_repr_apply b hlam ht]
        ring
      _ = inner ℝ u (abstractSpectralSemigroup b hlam t v) := b.tsum_inner_mul_inner _ _
  · rw [abstractSpectralSemigroup_of_neg b hlam (lt_of_not_ge ht)]
    simp
end DifferentialGeometry.Analysis.Parabolic
