/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# A fixed Gaussian factor survives the Volterra factorial series

This numerical step keeps the exact polynomial chain loss and factors out the
first positive residual time power before summation. It does not identify an
actual heat-kernel correction with a series or assume that identification.
-/
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace HeatKernel

/-- A chain's polynomial normalization loss has one exponential majorant. -/
theorem chainPolynomial_le_exponential {α : ℝ} (hα : 0 ≤ α) (k : ℕ) :
    (k + 1 : ℝ) ^ α ≤ ((2 : ℝ) ^ α) ^ k := by
  have hk : (k + 1 : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast Nat.succ_le_of_lt k.lt_two_pow_self
  rw [Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.rpow_le_rpow (by positivity) hk hα

/-- The coefficient at correction index k+1, before its fixed Gaussian factor. -/
def gaussianCorrectionCoefficient (A B α : ℝ) (m : ℕ) (h : ℝ) (k : ℕ) : ℝ :=
  B ^ (k + 2) * A ^ (k + 1) * (k + 2 : ℝ) ^ α * h ^ ((k + 1) * m) /
    ((k + 1).factorial : ℝ)

/-- A single first time power is retained, and all remaining powers are bounded
at the horizon. The coefficient can vanish; no division by it is used. -/
theorem gaussianCorrectionCoefficient_le {A B α h T : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hα : 0 ≤ α) (hh : 0 ≤ h) (hT : h ≤ T)
    (m k : ℕ) :
    gaussianCorrectionCoefficient A B α m h k ≤
      B * (A * B * 2 ^ α) * h ^ m *
        ((A * B * 2 ^ α) * T ^ m) ^ k / (k.factorial : ℝ) := by
  let C := A * B * 2 ^ α
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hT0 : 0 ≤ T := hh.trans hT
  have hp : (k + 2 : ℝ) ^ α ≤ ((2 : ℝ) ^ α) ^ (k + 1) := by
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
      chainPolynomial_le_exponential hα (k + 1)
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := by positivity
  have hfac' : (k.factorial : ℝ) ≤ ((k + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ k)
  calc
    gaussianCorrectionCoefficient A B α m h k ≤
        B ^ (k + 2) * A ^ (k + 1) * ((2 : ℝ) ^ α) ^ (k + 1) *
          h ^ ((k + 1) * m) / ((k + 1).factorial : ℝ) := by
      unfold gaussianCorrectionCoefficient
      gcongr
    _ = B * C * h ^ m * (C * h ^ m) ^ k / ((k + 1).factorial : ℝ) := by
      dsimp only [C]
      simp only [pow_succ, pow_mul, mul_pow]
      ring
    _ ≤ B * C * h ^ m * (C * T ^ m) ^ k / (k.factorial : ℝ) := by
      gcongr
    _ = _ := rfl

/-- Absolute convergence and a quantitative sum bound preserve the same supplied
nonnegative Gaussian factor. The constant is uniform for every gap below T. -/
theorem norm_tsum_le_gaussianCorrection {F : Type*} [NormedAddCommGroup F] [CompleteSpace F]
    {A B α h T G : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hα : 0 ≤ α)
    (hh : 0 ≤ h) (hT : h ≤ T) (hG : 0 ≤ G) (m : ℕ) (v : ℕ → F)
    (hv : ∀ k, ‖v k‖ ≤ gaussianCorrectionCoefficient A B α m h k * G) :
    Summable v ∧ Summable (fun k => ‖v k‖) ∧
      ‖∑' k, v k‖ ≤ B * (A * B * 2 ^ α) *
        Real.exp ((A * B * 2 ^ α) * T ^ m) * h ^ m * G := by
  let C := A * B * 2 ^ α
  let D := B * C * h ^ m * G
  have hb (k : ℕ) : ‖v k‖ ≤ D * ((C * T ^ m) ^ k / (k.factorial : ℝ)) := by
    calc
      _ ≤ gaussianCorrectionCoefficient A B α m h k * G := hv k
      _ ≤ (B * C * h ^ m * (C * T ^ m) ^ k / (k.factorial : ℝ)) * G :=
        mul_le_mul_of_nonneg_right (gaussianCorrectionCoefficient_le hA hB hα hh hT m k) hG
      _ = _ := by dsimp only [D]; ring
  have hs : HasSum (fun k => (C * T ^ m) ^ k / (k.factorial : ℝ))
      (Real.exp (C * T ^ m)) := by
    simpa only [← Real.exp_eq_exp_ℝ] using
      NormedSpace.expSeries_div_hasSum_exp (C * T ^ m)
  have hmajor : HasSum (fun k : ℕ => D * ((C * T ^ m) ^ k / (k.factorial : ℝ)))
      (D * Real.exp (C * T ^ m)) := HasSum.mul_left D hs
  have hnorm : Summable (fun k => ‖v k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hmajor.summable
  refine ⟨hnorm.of_norm, hnorm, ?_⟩
  calc
    ‖∑' k, v k‖ ≤ ∑' k, ‖v k‖ := by
      exact norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' k, D * ((C * T ^ m) ^ k / (k.factorial : ℝ)) :=
      by
        exact hnorm.tsum_le_tsum hb hmajor.summable
    _ = D * Real.exp (C * T ^ m) := by
      exact hmajor.tsum_eq
    _ = _ := by
      dsimp only [D, C]
      ring

/-- A common bound on the first time power times the Gaussian factor gives
uniform convergence of the actual correction series on the whole parameter set. -/
theorem tendstoUniformlyOn_gaussianCorrection {X F : Type*}
    [NormedAddCommGroup F] [CompleteSpace F]
    {A B α T D : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hα : 0 ≤ α)
    (m : ℕ) (h G : X → ℝ) (S : Set X)
    (hh : ∀ x ∈ S, 0 ≤ h x) (hT : ∀ x ∈ S, h x ≤ T)
    (hG : ∀ x ∈ S, 0 ≤ G x) (hD : ∀ x ∈ S, h x ^ m * G x ≤ D)
    (v : ℕ → X → F)
    (hv : ∀ k x, x ∈ S → ‖v k x‖ ≤ gaussianCorrectionCoefficient A B α m (h x) k * G x) :
    TendstoUniformlyOn (fun n x => ∑ k ∈ Finset.range n, v k x)
      (fun x => ∑' k, v k x) Filter.atTop S := by
  let C := A * B * 2 ^ α
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hs : Summable (fun k : ℕ => B * C * D *
      ((C * T ^ m) ^ k / (k.factorial : ℝ))) :=
    Summable.mul_left (B * C * D) (Real.summable_pow_div_factorial (C * T ^ m))
  apply tendstoUniformlyOn_tsum_nat hs
  intro k x hx
  have hT0 : 0 ≤ T := (hh x hx).trans (hT x hx)
  calc
    ‖v k x‖ ≤ gaussianCorrectionCoefficient A B α m (h x) k * G x := hv k x hx
    _ ≤ (B * C * h x ^ m * (C * T ^ m) ^ k / (k.factorial : ℝ)) * G x :=
      mul_le_mul_of_nonneg_right
        (gaussianCorrectionCoefficient_le hA hB hα (hh x hx) (hT x hx) m k) (hG x hx)
    _ = B * C * (h x ^ m * G x) * ((C * T ^ m) ^ k / (k.factorial : ℝ)) := by ring
    _ ≤ B * C * D * ((C * T ^ m) ^ k / (k.factorial : ℝ)) := by
      gcongr
      exact hD x hx

end HeatKernel
