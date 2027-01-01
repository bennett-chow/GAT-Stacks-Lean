/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.InnerProductSpace.OrderedBilinearNorm

/-! # Output composition in the actual ordered tensor norm

An operator bound in the specified inner product controls composition on the
output of an ordered bilinear tensor, with no dimension factor. The original
ambient norm is unchanged; positivity is obtained from the supplied actual
orthonormal basis.
-/

noncomputable section
namespace ContinuousLinearMap
open scoped BigOperators
variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [Fintype ι] [DecidableEq ι]

private theorem form_self_eq_sum_sq
    (g : V →L[ℝ] V →L[ℝ] ℝ) (b : Module.Basis ι ℝ V)
    (horth : ∀ i j, g (b i) (b j) = if i = j then 1 else 0) (v : V) :
    g v v = ∑ i, (g v (b i)) ^ 2 := by
  have hc (i : ι) : g v (b i) = b.repr v i := by
    conv_lhs => arg 1; rw [← b.sum_repr v]
    simp only [map_sum, sum_apply, map_smul, _root_.smul_apply, horth,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    simp
  calc
    _ = g v (∑ i, b.repr v i • b i) := by rw [b.sum_repr]
    _ = ∑ i, (g v (b i)) ^ 2 := by
      simp only [map_sum, map_smul, smul_eq_mul, hc, pow_two]

/-- A metric operator bound controls output composition in the full ordered
tensor norm. The form and basis are explicit, with no change of ambient norm. -/
theorem orderedBilinearNorm_postcomp_le_of_metric_bound
    (g : V →L[ℝ] V →L[ℝ] ℝ) (b : Module.Basis ι ℝ V)
    (horth : ∀ i j, g (b i) (b j) = if i = j then 1 else 0)
    (A : V →L[ℝ] V) (B : V →L[ℝ] V →L[ℝ] V)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hsmall : ∀ v, Real.sqrt (g (A v) (A v)) ≤ δ * Real.sqrt (g v v)) :
    orderedBilinearNorm g b ((compL ℝ V V V A).comp B) ≤
      δ * orderedBilinearNorm g b B := by
  have hn (v : V) : 0 ≤ g v v := by
    rw [form_self_eq_sum_sq g b horth]
    exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hs (v : V) : g (A v) (A v) ≤ δ ^ 2 * g v v := by
    have h := (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hδ (Real.sqrt_nonneg _))).mpr
      (hsmall v)
    simpa only [mul_pow, Real.sq_sqrt (hn _), Real.sq_sqrt (hn _)] using h
  have he (C : V →L[ℝ] V →L[ℝ] V) :
      orderedBilinearNorm g b C = Real.sqrt (∑ i, ∑ j, g (C (b i) (b j)) (C (b i) (b j))) := by
    simp only [orderedBilinearNorm, form_self_eq_sum_sq g b horth]
  rw [he, he]
  calc
    _ ≤ Real.sqrt (δ ^ 2 * ∑ i, ∑ j, g (B (b i) (b j)) (B (b i) (b j))) := by
      apply Real.sqrt_le_sqrt
      simp only [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      exact hs _
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ]

end ContinuousLinearMap
