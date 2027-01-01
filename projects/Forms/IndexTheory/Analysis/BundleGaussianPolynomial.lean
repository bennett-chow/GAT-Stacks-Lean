import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Module

/-! # Gaussian-weighted finite polynomials of bundle sections -/
noncomputable section
open scoped BigOperators
namespace DifferentialGeometry.Analysis.HeatEquation
variable {M : Type*} {V : M → Type*}
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]

/-- A finite Gaussian-weighted polynomial with specified section coefficients.
The energy and coefficients remain explicit; transport is proved separately. -/
def bundleGaussianPolynomial (d : ℝ) (e : M → ℝ)
    (a : ℕ → ∀ x, V x) (N : ℕ) (t : ℝ) (q : M) : V q :=
  ((4 * Real.pi * t) ^ (-d / 2) * Real.exp (-e q / (2 * t))) •
    ∑ k ∈ Finset.range (N + 1), t ^ k • a k q

private theorem hasDerivAt_gaussian (d e : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => (4 * Real.pi * s) ^ (-d / 2) * Real.exp (-e / (2 * s)))
      ((4 * Real.pi * t) ^ (-d / 2) * Real.exp (-e / (2 * t)) *
        (e / (2 * t ^ 2) - d / (2 * t))) t := by
  have hbase : 4 * Real.pi * t ≠ 0 := by positivity
  have hn := ((hasDerivAt_id t).const_mul (4 * Real.pi)).rpow_const
    (p := -d / 2) (Or.inl hbase)
  have he := ((hasDerivAt_const t (-e)).div
    ((hasDerivAt_id t).const_mul 2) (mul_ne_zero (by norm_num) ht.ne')).exp
  apply (hn.mul he).congr_deriv
  simp only [id_eq, Pi.div_apply, mul_one]
  rw [Real.rpow_sub_one hbase]
  field_simp
  ring

/-- Exact time derivative in the fixed output fiber, in every finite order. -/
theorem hasDerivAt_bundleGaussianPolynomial (d : ℝ) (e : M → ℝ)
    (a : ℕ → ∀ x, V x) (N : ℕ) (q : M) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => bundleGaussianPolynomial d e a N s q)
      (((4 * Real.pi * t) ^ (-d / 2) * Real.exp (-e q / (2 * t))) •
        ((e q / (2 * t ^ 2) - d / (2 * t)) •
            (∑ k ∈ Finset.range (N + 1), t ^ k • a k q) +
          ∑ k ∈ Finset.range (N + 1), ((k : ℝ) * t ^ (k - 1)) • a k q)) t := by
  have hs : HasDerivAt
      (fun s : ℝ => ∑ k ∈ Finset.range (N + 1), s ^ k • a k q)
      (∑ k ∈ Finset.range (N + 1), ((k : ℝ) * t ^ (k - 1)) • a k q) t := by
    have h := HasDerivAt.sum (u := Finset.range (N + 1))
      (fun k _ => ((hasDerivAt_id t).pow k).smul_const (a k q))
    convert h using 1
    · ext s
      simp only [Finset.sum_apply, Pi.pow_apply, id_eq]
    · simp only [id_eq, mul_one]
  apply ((hasDerivAt_gaussian d (e q) ht).smul hs).congr_deriv
  simp only [smul_add, smul_smul]
  abel

end DifferentialGeometry.Analysis.HeatEquation
