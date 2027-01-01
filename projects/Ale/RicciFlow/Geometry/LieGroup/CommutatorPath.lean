/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.AdjointBounds
import RicciFlow.Geometry.LieGroup.OrderedExponential
import RicciFlow.Geometry.LieGroup.InverseDifferential

/-! # Actual commutator paths and their logarithmic speed

The path is the literal product g exp(tY) g⁻¹ exp(tY)⁻¹. Differentiating its
actual group factors retains the adjoint deviation, and hence both lengths
in the small-exponential estimate.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Manifold Set
open scoped Manifold ContDiff
namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [T2Space G] [I.Boundaryless]
private local instance : LieGroup I (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)

/-- The exact left logarithmic velocity of the actual commutator path. -/
theorem leftTrivializedDifferential_commutator_oneParameter (g : G) (y : E) (t : ℝ) :
    leftTrivializedDifferential (I := I) (J := 𝓘(ℝ, ℝ))
      (fun s => g * oneParameterCurve (I := I) (G := G) y s * g⁻¹ *
        (oneParameterCurve (I := I) (G := G) y s)⁻¹) t (1 : ℝ) =
      adjointContinuous (I := I) (oneParameterCurve (I := I) (G := G) y t)
        ((show E from adjointContinuous (I := I) g y) - y) := by
  let β : ℝ → G := oneParameterCurve (I := I) (G := G) y
  have hβc : ContMDiff 𝓘(ℝ, ℝ) I ∞ β := contMDiff_oneParameterCurve y
  have hβ : MDifferentiableAt 𝓘(ℝ, ℝ) I β t :=
    hβc.mdifferentiableAt (by simp)
  have hleft : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s => g * β s) t :=
    (contMDiff_const.mul hβc).mdifferentiableAt (by simp)
  have hconj : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s => g * β s * g⁻¹) t :=
    ((contMDiff_const.mul hβc).mul contMDiff_const).mdifferentiableAt (by simp)
  have hd : leftTrivializedDifferential (I := I) (J := 𝓘(ℝ, ℝ)) β t (1 : ℝ) = y := by
    simpa only [ContinuousLinearMap.id_apply, one_smul] using
      leftTrivializedDifferential_oneParameter_comp (I := I) (G := G) y
        (ContinuousLinearMap.id ℝ ℝ) t 1
  have hc : leftTrivializedDifferential (I := I) (J := 𝓘(ℝ, ℝ))
      (fun s => g * β s * g⁻¹) t =
      (adjointContinuous (I := I) g).comp
        (leftTrivializedDifferential (I := I) (J := 𝓘(ℝ, ℝ)) β t) := by
    rw [leftTrivializedDifferential_mul hleft mdifferentiableAt_const,
      leftTrivializedDifferential_mul mdifferentiableAt_const hβ]
    simp only [leftTrivializedDifferential_const, ContinuousLinearMap.comp_zero,
      zero_add, add_zero, inv_inv]
  change leftTrivializedDifferential (I := I) (J := 𝓘(ℝ, ℝ))
    (fun s => (g * β s * g⁻¹) * (β s)⁻¹) t (1 : ℝ) = _
  rw [leftTrivializedDifferential_mul_inv hconj hβ, hc]
  simp only [ContinuousLinearMap.comp_apply, sub_apply, hd]
  rfl

/-- The actual commutator logarithmic speed retains both input lengths on
the uniform bracket-normalized region. -/
theorem norm_leftTrivializedDifferential_commutator_exp_le (x y : E)
    (hx : ‖tangentBracket (I := I) (G := G)‖ * ‖x‖ ≤ 1 / 4)
    (hy : ‖tangentBracket (I := I) (G := G)‖ * ‖y‖ ≤ 1 / 4)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(show E from leftTrivializedDifferential (I := I) (J := 𝓘(ℝ, ℝ))
      (fun s => exp (I := I) (G := G) x * oneParameterCurve (I := I) (G := G) y s *
        (exp (I := I) (G := G) x)⁻¹ *
        (oneParameterCurve (I := I) (G := G) y s)⁻¹) t (1 : ℝ))‖ ≤
      4 * ‖tangentBracket (I := I) (G := G)‖ * ‖x‖ * ‖y‖ := by
  let k := ‖tangentBracket (I := I) (G := G)‖
  have hk : 0 ≤ k := norm_nonneg _
  have he : Real.exp (1 / 4 : ℝ) ≤ 2 := by
    have h := Real.exp_bound_div_one_sub_of_interval
      (show (0 : ℝ) ≤ 1 / 4 by norm_num) (show (1 / 4 : ℝ) < 1 by norm_num)
    norm_num at h
    linarith
  have hty : k * ‖t • y‖ ≤ 1 / 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    calc
      _ ≤ k * ‖y‖ := mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (norm_nonneg y) ht.2) hk
      _ ≤ _ := hy
  have hb : ‖(show E →L[ℝ] E from
      adjointContinuous (I := I) (oneParameterCurve (I := I) (G := G) y t))‖ ≤ 2 := by
    rw [← exp_smul]
    exact (norm_adjoint_exp_le (I := I) (G := G) (t • y)).trans
      ((Real.exp_le_exp.mpr hty).trans he)
  have ha : ‖(show E →L[ℝ] E from
      adjointContinuous (I := I) (exp (I := I) (G := G) x)) -
        ContinuousLinearMap.id ℝ E‖ ≤ 2 * k * ‖x‖ := by
    have he' := Real.abs_exp_sub_one_le
      (show |k * ‖x‖| ≤ 1 by rw [abs_of_nonneg (mul_nonneg hk (norm_nonneg x))]; linarith)
    rw [abs_of_nonneg (mul_nonneg hk (norm_nonneg x))] at he'
    have hd := norm_adjoint_exp_sub_id_le (I := I) (G := G) x
    dsimp only [k] at he' ⊢
    linarith [le_abs_self (Real.exp (k * ‖x‖) - 1)]
  rw [leftTrivializedDifferential_commutator_oneParameter]
  let A : E →L[ℝ] E := adjointContinuous (I := I) (exp (I := I) (G := G) x)
  let B : E →L[ℝ] E := adjointContinuous (I := I) (oneParameterCurve (I := I) (G := G) y t)
  change ‖B (A y - y)‖ ≤ _
  have hay : ‖A y - y‖ ≤ (2 * k * ‖x‖) * ‖y‖ := by
    exact ((A - ContinuousLinearMap.id ℝ E).le_opNorm y).trans
      (mul_le_mul_of_nonneg_right ha (norm_nonneg y))
  have hmul := mul_le_mul hb hay (norm_nonneg (A y - y)) (by norm_num : (0 : ℝ) ≤ 2)
  exact (B.le_opNorm _).trans (hmul.trans_eq (by dsimp only [k]; ring))

end LieGroup
