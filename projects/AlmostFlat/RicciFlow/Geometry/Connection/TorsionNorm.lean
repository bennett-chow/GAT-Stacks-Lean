/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted for new contributions by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Ordered coefficient norms of torsion

The actual difference tensor is section-first and direction-second. Its
alternation is the difference of the actual torsions. Summing over all ordered
slots gives the bound by twice the coefficient norm of the difference.
The pairing and test vectors are explicit: for an orthonormal basis and its
metric these are precisely the Hilbert--Schmidt tensor norms, without a `1/2`.
-/

noncomputable section
open Bundle FiberBundle Set
open scoped Manifold ContDiff

namespace CovariantDerivative
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]

/-- Torsion difference is the alternation of the actual connection difference.
The difference tensor's first slot is the section vector, its second the direction. -/
theorem torsion_sub_eq_difference
    (D N : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x : M) (v w : TangentSpace I x) :
    D.torsion x v w - N.torsion x v w =
      D.difference N x w v - D.difference N x v w := by
  have hd (u : TangentSpace I x) :
      D.difference N x u = D (extend E u) x - N (extend E u) x := by
    simpa [CovariantDerivative.difference] using (IsCovariantDerivativeOn.difference_apply
      (hcov := D.isCovariantDerivativeOnUniv) (hcov' := N.isCovariantDerivativeOnUniv)
      (hx := mem_univ x) (mdifferentiableAt_extend I E u))
  rw [D.torsion_apply_eq_extend, N.torsion_apply_eq_extend, hd v, hd w]
  simp only [sub_apply]
  simp only [extend_apply_self]
  abel

private theorem sum_sq_alternation_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ι → κ → ℝ) :
    (∑ i, ∑ j, ∑ k, (a i j k - a j i k)^2) ≤
      4 * ∑ i, ∑ j, ∑ k, (a i j k)^2 := by
  calc
    _ ≤ ∑ i, ∑ j, ∑ k, (2 * (a i j k)^2 + 2 * (a j i k)^2) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro k _
      nlinarith [sq_nonneg (a i j k + a j i k)]
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [show (∑ i, ∑ j, ∑ k, (a j i k)^2) =
        ∑ i, ∑ j, ∑ k, (a i j k)^2 from Finset.sum_comm]
      ring

/-- The squared ordered coefficient norm of a torsion difference is at most
four times that of the actual connection difference. The output test family
may have a different finite index type. -/
theorem sum_sq_torsion_sub_le_four_mul_sum_sq_difference
    (D N : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x : M) (g : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι → TangentSpace I x) (f : κ → TangentSpace I x) :
    (∑ i, ∑ j, ∑ k, (g (D.torsion x (e i) (e j) - N.torsion x (e i) (e j)) (f k))^2) ≤
      4 * ∑ i, ∑ j, ∑ k, (g (D.difference N x (e j) (e i)) (f k))^2 := by
  simp_rw [torsion_sub_eq_difference, map_sub, sub_apply]
  exact sum_sq_alternation_le (fun i j k => g (D.difference N x (e j) (e i)) (f k))

/-- The exact ordered-slot norm estimate, retaining its factor `2`. No ambient
operator norm or factorial-normalized exterior norm is substituted. -/
theorem sqrt_sum_sq_torsion_sub_le_two_mul_sqrt_sum_sq_difference
    (D N : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x : M) (g : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι → TangentSpace I x) (f : κ → TangentSpace I x) :
    Real.sqrt (∑ i, ∑ j, ∑ k,
      (g (D.torsion x (e i) (e j) - N.torsion x (e i) (e j)) (f k))^2) ≤
      2 * Real.sqrt (∑ i, ∑ j, ∑ k, (g (D.difference N x (e j) (e i)) (f k))^2) := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have h := D.sum_sq_torsion_sub_le_four_mul_sum_sq_difference N x g e f
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  norm_num only [show (2 : ℝ)^2 = 4 by norm_num]
  exact h

/-- For a reference connection torsion-free at the point and a family parallel
there for `D`, torsion is bounded by twice the ordered coefficient norm of the
reference derivatives of that family. Only pointwise differentiability and
parallelism are needed; global frames or global parallel sections are not assumed. -/
theorem sqrt_sum_sq_torsion_le_two_mul_sqrt_sum_sq_of_parallel
    (D N : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x : M) (g : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : ι → ∀ y : M, TangentSpace I y) (f : κ → TangentSpace I x)
    (hX : ∀ i, MDifferentiableAt I I.tangent (T% (X i)) x)
    (hD : ∀ i, D (X i) x = 0) (hN : N.torsion x = 0) :
    Real.sqrt (∑ i, ∑ j, ∑ k, (g (D.torsion x (X i x) (X j x)) (f k))^2) ≤
      2 * Real.sqrt (∑ i, ∑ j, ∑ k, (g (N (X j) x (X i x)) (f k))^2) := by
  have hd (j : ι) : D.difference N x (X j x) = -N (X j) x := by
    have h := IsCovariantDerivativeOn.difference_apply
      (hcov := D.isCovariantDerivativeOnUniv) (hcov' := N.isCovariantDerivativeOnUniv)
      (hx := mem_univ x) (hX j)
    simpa only [CovariantDerivative.difference, hD, zero_sub] using h
  have h := D.sqrt_sum_sq_torsion_sub_le_two_mul_sqrt_sum_sq_difference N x g
    (fun i => X i x) f
  simpa only [hN, zero_apply, sub_zero, hd, neg_apply, map_neg, neg_sq] using h

end CovariantDerivative
