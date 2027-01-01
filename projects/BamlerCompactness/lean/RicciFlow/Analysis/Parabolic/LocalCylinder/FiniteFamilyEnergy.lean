/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.LocalCylinder.OperatorLinear
import RicciFlow.Analysis.Calculus.FiniteSquareEnergy

/-! # Actual finite-family parabolic energies and source absorption -/
set_option autoImplicit false
noncomputable section
open Set
namespace RicciFlow.Analysis.Parabolic.LocalCylinder
variable {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype ι] [Fintype κ]

/-- Exact operator identity for the sum of squares of an actual finite
family. Each source is the actual operator of the corresponding field. -/
theorem cylinderOperator_finite_square_energy
    (a b : ℝ) (e : ι → E) (A : ℝ → E → Matrix ι ι ℝ) (drift : ℝ → E → E)
    (u : κ → ℝ → E → ℝ) (t : ℝ) (x : E)
    (hut : ∀ k, DifferentiableWithinAt ℝ (fun s => u k s x) (Icc a b) t)
    (hu : ∀ k, ContDiffAt ℝ 2 (u k t) x) :
    cylinderOperator a b e A drift (fun s y => ∑ k, u k s y ^ 2) t x =
      2 * ∑ k, u k t x * cylinderOperator a b e A drift (u k) t x -
        2 * ∑ k, ∑ i, ∑ j, A t x i j *
          fderiv ℝ (u k t) x (e i) * fderiv ℝ (u k t) x (e j) := by
  rw [cylinderOperator_sum a b e A drift (fun k s y => u k s y ^ 2) t x
    (fun k => (hut k).pow 2) (fun k => (hu k).pow 2)]
  have hs (k : κ) := cylinderOperator_sq a b e A drift (u k) t x (hut k) (hu k)
  simp_rw [hs]
  simp only [Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]

/-- A squared bound on the actual family sources yields a coercive energy
inequality. This is an intermediate estimate for differentiated equations;
the source bound must subsequently be proved from their actual commutators. -/
theorem cylinderOperator_finite_energy_le_of_source_bound
    (a b : ℝ) (e : OrthonormalBasis ι ℝ E)
    (A : ℝ → E → Matrix ι ι ℝ) (drift : ℝ → E → E)
    (u : κ → ℝ → E → ℝ) (t : ℝ) (x : E)
    (hut : ∀ k, DifferentiableWithinAt ℝ (fun s => u k s x) (Icc a b) t)
    (hu : ∀ k, ContDiffAt ℝ 2 (u k t) x)
    {ell K low : ℝ} (hell : 0 < ell) (hlow : 0 ≤ low)
    (helliptic : ∀ z : ι → ℝ, ell * (∑ i, z i ^ 2) ≤
      ∑ i, ∑ j, A t x i j * z i * z j)
    (hsource : (∑ k, cylinderOperator a b e A drift (u k) t x ^ 2) ≤
      K ^ 2 * (low + ∑ k, ‖fderiv ℝ (u k t) x‖ ^ 2)) :
    cylinderOperator a b e A drift (fun s y => ∑ k, u k s y ^ 2) t x ≤
      -ell * (∑ k, ‖fderiv ℝ (u k t) x‖ ^ 2) +
        (1 + (1 + K ^ 2) / ell + ell) * ((∑ k, u k t x ^ 2) + low) := by
  let T := (1 + K ^ 2) / ell
  have hT : 0 < T := by dsimp [T]; positivity
  have hy (k : κ) : 2 * u k t x * cylinderOperator a b e A drift (u k) t x ≤
      T * u k t x ^ 2 + cylinderOperator a b e A drift (u k) t x ^ 2 / T := by
    apply (mul_le_mul_iff_right₀ hT).mp
    field_simp
    nlinarith [sq_nonneg (T * u k t x - cylinderOperator a b e A drift (u k) t x)]
  have hys := Finset.sum_le_sum (s := Finset.univ) (fun k _ => hy k)
  simp only [mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div] at hys
  have hc (k : κ) := helliptic (fun i => fderiv ℝ (u k t) x (e i))
  simp_rw [← e.norm_dual] at hc
  have hcs := Finset.sum_le_sum (s := Finset.univ) (fun k _ => hc k)
  rw [← Finset.mul_sum] at hcs
  have hs := div_le_div_of_nonneg_right hsource hT.le
  have hKT : K ^ 2 / T ≤ ell := by
    apply (div_le_iff₀ hT).2
    dsimp [T]
    field_simp
    nlinarith
  have hN : 0 ≤ ∑ k, ‖fderiv ℝ (u k t) x‖ ^ 2 :=
    Finset.sum_nonneg (fun k _ => sq_nonneg _)
  have hE : 0 ≤ ∑ k, u k t x ^ 2 := Finset.sum_nonneg (fun k _ => sq_nonneg _)
  have hKbound := mul_le_mul_of_nonneg_right hKT (add_nonneg hlow hN)
  have hcoef₁ : T ≤ 1 + T + ell := by linarith
  have hcoef₂ : ell ≤ 1 + T + ell := by linarith
  have he := mul_le_mul_of_nonneg_right hcoef₁ hE
  have hl := mul_le_mul_of_nonneg_right hcoef₂ hlow
  rw [cylinderOperator_finite_square_energy a b e A drift u t x hut hu]
  change _ ≤ -ell * _ + (1 + T + ell) * _
  simp only [div_eq_mul_inv] at hys hs hKbound
  nlinarith only [hys, hcs, hs, hKbound, he, hl]

end RicciFlow.Analysis.Parabolic.LocalCylinder
