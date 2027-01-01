/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeFlatSchauder
import OriginalChartMetricOrdersSources

/-! # The frozen metric trace under a linear change of coordinates -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- The cost of a frozen frame depends only on the two operator
bounds. This estimate is for the signed trace used in the chart. -/
def nativeLinearSchauderContract : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] (D : ℝ), 1 ≤ D →
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (L : E ≃L[ℝ] E),
      ‖(L : E →L[ℝ] E)‖ ≤ D → ‖(L.symm : E →L[ℝ] E)‖ ≤ D →
      ∀ (u : E → ℝ) (C : ℝ), ContDiff ℝ ∞ u → HasCompactSupport u →
        0 ≤ C → (∀ x, |u x| ≤ C) →
        let e := (stdOrthonormalBasis ℝ E).toBasis.map L.toLinearEquiv
        let f := fun x => nativeMetricTrace e x u
        (∀ x, |f x| ≤ C) → (∀ x y, |f x - f y| ≤ C * Real.sqrt ‖x - y‖) →
        nativeHessianBound univ (A * C) u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "Hess" => (E →L[ℝ] E →L[ℝ] ℝ)

private theorem pull_hessian (u : E → ℝ) (hu : ContDiff ℝ ∞ u) (L : E ≃L[ℝ] E)
    (z v w : E) :
    fderiv ℝ (fderiv ℝ (u ∘ L)) z v w = fderiv ℝ (fderiv ℝ u) (L z) (L v) (L w) := by
  have hh : ContDiff ℝ ∞ (u ∘ L) := hu.comp L.contDiff
  have hd : Differentiable ℝ (fderiv ℝ u) :=
    (hu.fderiv_right (m := 1) (by simp)).differentiable (by simp)
  have hd' : Differentiable ℝ (fderiv ℝ (u ∘ L)) :=
    (hh.fderiv_right (m := 1) (by simp)).differentiable (by simp)
  have he : (fun x => fderiv ℝ (u ∘ L) x w) =
      (fun y => fderiv ℝ u y (L w)) ∘ L := by
    ext x
    rw [fderiv_comp x (hu.differentiable (by simp) _) L.differentiableAt, L.fderiv]
    rfl
  have h := congrArg (fun f => fderiv ℝ f z v) he
  have hf := (hd (L z)).clm_apply (differentiableAt_const (L w))
  rw [fderiv_clm_apply (hd' z) (differentiableAt_const w),
    fderiv_comp z hf L.differentiableAt, L.fderiv,
    fderiv_clm_apply (hd (L z)) (differentiableAt_const (L w))] at h
  simpa using h

private theorem pull_root (L : E ≃L[ℝ] E) (D : ℝ) (hD : 1 ≤ D)
    (hl : ‖(L : E →L[ℝ] E)‖ ≤ D) (x y : E) :
    Real.sqrt ‖L x - L y‖ ≤ D * Real.sqrt ‖x - y‖ := by
  rw [← map_sub]
  have h₀ := zero_le_one.trans hD
  have he : ‖L (x - y)‖ ≤ D ^ 2 * ‖x - y‖ :=
    ((L : E →L[ℝ] E).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hl.trans (by nlinarith)) (norm_nonneg _))
  refine (Real.sqrt_le_sqrt he).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg D), Real.sqrt_sq h₀]

private theorem pull_back_norm (L : E ≃L[ℝ] E) (D : ℝ)
    (hl : ‖(L.symm : E →L[ℝ] E)‖ ≤ D) (P Q : Hess)
    (he : ∀ v w, Q v w = P (L v) (L w)) : ‖P‖ ≤ D ^ 2 * ‖Q‖ := by
  have hd (x : E) : ‖L.symm x‖ ≤ D * ‖x‖ :=
    ((L.symm : E →L[ℝ] E).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right hl (norm_nonneg _))
  refine P.opNorm_le_bound₂ (by positivity) fun v w => ?_
  have h := Q.le_opNorm₂ (L.symm v) (L.symm w)
  rw [he, L.apply_symm_apply, L.apply_symm_apply] at h
  refine h.trans ?_
  calc
    _ ≤ ‖Q‖ * (D * ‖v‖) * (D * ‖w‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hd v) (norm_nonneg _)) (hd w)
        (norm_nonneg _) (mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans (hd v)))
    _ = _ := by ring

private theorem pull_back_estimate (u : E → ℝ) (hu : ContDiff ℝ ∞ u)
    (L : E ≃L[ℝ] E) (D M : ℝ) (hd : 1 ≤ D) (hm : 0 ≤ M)
    (hl : ‖(L.symm : E →L[ℝ] E)‖ ≤ D)
    (h : nativeHessianBound univ M (u ∘ L)) :
    nativeHessianBound univ (D ^ 3 * M) u := by
  have hd₀ := zero_le_one.trans hd
  let P := fderiv ℝ (fderiv ℝ u)
  let Q := fderiv ℝ (fderiv ℝ (u ∘ L))
  have he (x v w : E) : Q (L.symm x) v w = P x (L v) (L w) := by
    unfold Q P
    rw [pull_hessian u hu, L.apply_symm_apply]
  constructor
  · intro x _
    have hb := pull_back_norm L D hl (P x) (Q (L.symm x)) (he x)
    exact hb.trans (mul_le_mul (pow_le_pow_right₀ hd (by decide : 2 ≤ 3))
      (h.1 _ (mem_univ _)) (norm_nonneg _) (by positivity))
  intro x _ y _
  have hb := pull_back_norm L D hl (P x - P y) (Q (L.symm x) - Q (L.symm y))
    (by intro v w; simp only [sub_apply, he])
  refine hb.trans ?_
  have h₁ := h.2 (L.symm x) (mem_univ _) (L.symm y) (mem_univ _)
  have h₂ := (h₁.trans (mul_le_mul_of_nonneg_left (pull_root L.symm D hd hl x y) hm))
  exact (mul_le_mul_of_nonneg_left h₂ (sq_nonneg D)).trans_eq (by ring)

/-- Pull the equation to the orthonormal frame, apply the
flat estimate, then return both slots and the half Hölder bound. -/
theorem native_linear_schauder : nativeLinearSchauderContract := by
  intro E _ _ _ _ D hd
  obtain ⟨A, ha, hA⟩ := native_flat_schauder E
  have hd₀ := zero_le_one.trans hd
  have ha₀ := zero_le_one.trans ha
  refine ⟨D ^ 3 * (A * D), one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd)
    (one_le_mul_of_one_le_of_one_le ha hd), ?_⟩
  intro L hl hl' u C hu hk hc hb e f hf hh
  let b := stdOrthonormalBasis ℝ E
  have he (x : E) : (∑ i, fderiv ℝ (fderiv ℝ (u ∘ L)) x (b i) (b i)) = -f (L x) := by
    simp only [f, nativeMetricTrace, neg_neg, pull_hessian u hu]
    rfl
  have hC : C ≤ D * C := le_mul_of_one_le_left hc hd
  have h := hA (u ∘ L) (D * C) (hu.comp L.contDiff)
    (hk.comp_homeomorph L.toHomeomorph) (hc.trans hC) (fun x => (hb (L x)).trans hC)
  have h₀ : nativeHessianBound univ (A * (D * C)) (u ∘ L) := by
    apply h
    · intro x
      change |∑ i, fderiv ℝ (fderiv ℝ (u ∘ L)) x (b i) (b i)| ≤ D * C
      rw [he x, abs_neg]
      exact (hf (L x)).trans hC
    intro x y
    change |(∑ i, fderiv ℝ (fderiv ℝ (u ∘ L)) x (b i) (b i)) -
      ∑ i, fderiv ℝ (fderiv ℝ (u ∘ L)) y (b i) (b i)| ≤ D * C * Real.sqrt ‖x - y‖
    rw [he x, he y, neg_sub_neg, abs_sub_comm]
    refine (hh (L x) (L y)).trans ?_
    exact (mul_le_mul_of_nonneg_left (pull_root L D hd hl x y) hc).trans_eq (by ring)
  rw [mul_assoc (D ^ 3), mul_assoc A]
  exact pull_back_estimate u hu L D _ hd (by positivity) hl' h₀

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_linear_schauder))

end DifferentialGeometry.PDE.RicciFlow
end
