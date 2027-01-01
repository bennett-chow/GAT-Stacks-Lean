import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Cutoff commutator bounds

If a kernel and its `u`-derivative are bounded by `A (1/t)^N e^{-(u-v)²/8t}` and the cutoff
derivatives live at distance at least `δ` from the support of the other cutoff, then the
commutator error is bounded by `C e^{-δ²/16t}` with `C` independent of `t`.
-/
noncomputable section
open Set

namespace IndexTheory

/-! ### The cut-off commutator error of a Gaussian kernel (APS step A2.4)

Let `K_t(u, v)` and its `u`-derivative `K^{(u)}_t(u, v)` be bounded by `A (1/t)^N e^{-(u-v)²/8t}`
for `0 < t ≤ 1`. For cutoffs `ψ` (whose derivatives live in `[a, ∞)`) and `φ` (supported in
`(-∞, c]`) with `a - c ≥ δ > 0`, the commutator error
`R_t(u, v) = -(ψ''(u) K_t(u,v) + 2 ψ'(u) K^{(u)}_t(u,v)) φ(v)`
satisfies `‖R_t(u,v)‖ ≤ C e^{-δ²/16t}` uniformly: the polynomial blow-up `(1/t)^N` is absorbed by
half of the Gaussian. -/

/-- `(1/t)^N e^{-2a/t} ≤ (N!/a^N) e^{-a/t}` for `t > 0`. -/
theorem inv_pow_mul_exp_le (N : ℕ) {a : ℝ} (ha : 0 < a) {t : ℝ} (ht : 0 < t) :
    (1 / t) ^ N * Real.exp (-(2 * a) / t) ≤ (N.factorial / a ^ N) * Real.exp (-a / t) := by
  have h := Real.pow_div_factorial_le_exp (x := a / t) (by positivity) N
  have hfac : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  have haN : 0 < a ^ N := pow_pos ha N
  rw [div_le_iff₀ hfac, div_pow] at h
  have hsplit : Real.exp (-(2 * a) / t) = Real.exp (-a / t) * Real.exp (-a / t) := by
    rw [← Real.exp_add]; ring_nf
  have hinv : Real.exp (a / t) * Real.exp (-a / t) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have he := (Real.exp_pos (-a / t)).le
  rw [hsplit, div_pow, one_pow]
  have key : 1 / t ^ N * Real.exp (-a / t) ≤ N.factorial / a ^ N := by
    rw [le_div_iff₀ haN]
    calc 1 / t ^ N * Real.exp (-a / t) * a ^ N = a ^ N / t ^ N * Real.exp (-a / t) := by ring
      _ ≤ Real.exp (a / t) * N.factorial * Real.exp (-a / t) :=
          mul_le_mul_of_nonneg_right h he
      _ = N.factorial * (Real.exp (a / t) * Real.exp (-a / t)) := by ring
      _ = N.factorial := by rw [hinv, mul_one]
  calc 1 / t ^ N * (Real.exp (-a / t) * Real.exp (-a / t))
      = (1 / t ^ N * Real.exp (-a / t)) * Real.exp (-a / t) := by ring
    _ ≤ (N.factorial / a ^ N) * Real.exp (-a / t) := mul_le_mul_of_nonneg_right key he

/-- **The commutator error of a cut-off Gaussian kernel is exponentially small.** -/
theorem norm_cutoffCommutator_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {X : Type*} {A : ℝ} {N : ℕ} {δ a c : ℝ} (hδ : 0 < δ) (hac : δ ≤ a - c)
    {ψ' ψ'' φ : ℝ → ℝ} {Bψ Bφ : ℝ} (hψ' : ∀ u, |ψ' u| ≤ Bψ) (hψ'' : ∀ u, |ψ'' u| ≤ Bψ)
    (hφ : ∀ v, |φ v| ≤ Bφ) (hψsupp : ∀ u, u < a → ψ' u = 0 ∧ ψ'' u = 0)
    (hφsupp : ∀ v, c < v → φ v = 0)
    {K Ku : X → X → F} (pr : X → ℝ) {t : ℝ} (ht : 0 < t)
    (hK : ∀ p q, ‖K p q‖ ≤ A * (1 / t) ^ N * Real.exp (-(pr p - pr q) ^ 2 / (8 * t)))
    (hKu : ∀ p q, ‖Ku p q‖ ≤ A * (1 / t) ^ N * Real.exp (-(pr p - pr q) ^ 2 / (8 * t)))
    (hA : 0 ≤ A) (hB : 0 ≤ Bψ) (hBφ : 0 ≤ Bφ) (p q : X) :
    ‖φ (pr q) • (ψ'' (pr p) • K p q + (2 * ψ' (pr p)) • Ku p q)‖ ≤
      Bφ * (3 * Bψ * A * (N.factorial / (δ ^ 2 / 16) ^ N)) *
        Real.exp (-(δ ^ 2 / 16) / t) := by
  by_cases hu : pr p < a
  · obtain ⟨h1, h2⟩ := hψsupp _ hu
    rw [h1, h2, zero_smul, mul_zero, zero_smul, add_zero, smul_zero, norm_zero]
    positivity
  by_cases hv : c < pr q
  · rw [hφsupp _ hv, zero_smul, norm_zero]
    positivity
  rw [not_lt] at hu hv
  have hsep : δ ^ 2 ≤ (pr p - pr q) ^ 2 := by nlinarith
  have hG : Real.exp (-(pr p - pr q) ^ 2 / (8 * t)) ≤ Real.exp (-(2 * (δ ^ 2 / 16)) / t) := by
    rw [Real.exp_le_exp, div_le_div_iff₀ (by positivity) ht]
    nlinarith
  have hpoly := inv_pow_mul_exp_le N (a := δ ^ 2 / 16) (by positivity) ht
  have hKb : ‖K p q‖ ≤ A * ((N.factorial / (δ ^ 2 / 16) ^ N) * Real.exp (-(δ ^ 2 / 16) / t)) := by
    refine (hK p q).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hG (by positivity)).trans hpoly) hA
  have hKub : ‖Ku p q‖ ≤
      A * ((N.factorial / (δ ^ 2 / 16) ^ N) * Real.exp (-(δ ^ 2 / 16) / t)) := by
    refine (hKu p q).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hG (by positivity)).trans hpoly) hA
  set S := A * ((N.factorial / (δ ^ 2 / 16) ^ N) * Real.exp (-(δ ^ 2 / 16) / t)) with hS
  have hS0 : 0 ≤ S := by positivity
  rw [norm_smul, Real.norm_eq_abs]
  have hin : ‖ψ'' (pr p) • K p q + (2 * ψ' (pr p)) • Ku p q‖ ≤ 3 * Bψ * S := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_two]
    have := mul_le_mul (hψ'' (pr p)) hKb (norm_nonneg _) hB
    have := mul_le_mul (mul_le_mul_of_nonneg_left (hψ' (pr p)) (by norm_num : (0 : ℝ) ≤ 2)) hKub
      (norm_nonneg _) (by positivity)
    nlinarith
  calc |φ (pr q)| * ‖ψ'' (pr p) • K p q + (2 * ψ' (pr p)) • Ku p q‖
      ≤ Bφ * (3 * Bψ * S) := mul_le_mul (hφ _) hin (norm_nonneg _) hBφ
    _ = Bφ * (3 * Bψ * A * (N.factorial / (δ ^ 2 / 16) ^ N)) *
          Real.exp (-(δ ^ 2 / 16) / t) := by rw [hS]; ring

end IndexTheory
