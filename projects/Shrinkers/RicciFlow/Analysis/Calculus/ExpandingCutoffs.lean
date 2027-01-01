/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Expanding smooth cutoffs on finite-dimensional inner-product spaces -/

set_option autoImplicit false
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace RicciFlow.Analysis.Calculus
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- One expanding cutoff family has derivative bounds of every order, with
order `k` decaying as `(n+1)⁻ᵏ`, and equals one near each compact set eventually. -/
theorem exists_expanding_smooth_cutoffs_all_derivatives :
    ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧ ∃ χ : ℕ → E → ℝ,
      (∀ n, ContDiff ℝ ∞ (χ n) ∧ HasCompactSupport (χ n)) ∧
      (∀ n x, χ n x ∈ Icc (0 : ℝ) 1) ∧
      (∀ k n x, ‖iteratedFDeriv ℝ k (χ n) x‖ ≤ C k / ((n : ℝ) + 1) ^ k) ∧
      (∀ K : Set E, IsCompact K → ∀ᶠ n in atTop,
        ∀ x ∈ K, χ n =ᶠ[𝓝 x] (fun _ => 1)) := by
  let b : ContDiffBump (0 : E) :=
    { rIn := 1, rOut := 2, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  have hb (k : ℕ) : ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ k b x‖ ≤ C :=
    ((b.contDiff (n := k)).continuous_iteratedFDeriv (by rfl)).bounded_above_of_compact_support
      (b.hasCompactSupport.iteratedFDeriv k)
  choose C hC using hb
  have hC0 (k : ℕ) : 0 ≤ C k := (norm_nonneg (iteratedFDeriv ℝ k b 0)).trans (hC k 0)
  let a (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  have ha (n : ℕ) : 0 < a n := inv_pos.mpr (by positivity)
  let χ (n : ℕ) (x : E) := b (a n • x)
  have hχ (n : ℕ) : ContDiff ℝ ∞ (χ n) := b.contDiff.comp (contDiff_id.const_smul (a n))
  refine ⟨C, hC0, χ, ?_, ?_, ?_, ?_⟩
  · intro n
    exact ⟨hχ n, b.hasCompactSupport.comp_smul (ha n).ne'⟩
  · intro n x
    exact ⟨b.nonneg, b.le_one⟩
  · intro k n x
    change ‖iteratedFDeriv ℝ k (fun z => b (a n • z)) x‖ ≤ _
    rw [iteratedFDeriv_comp_const_smul (a n) (b.contDiff (n := k)),
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (ha n).le k)]
    calc
      _ ≤ a n ^ k * C k := mul_le_mul_of_nonneg_left (hC k _) (pow_nonneg (ha n).le k)
      _ = C k / ((n : ℝ) + 1) ^ k := by simp only [a, inv_pow, div_eq_mul_inv, mul_comm]
  · intro K hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
    filter_upwards
      [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (max 0 R))] with n hn
    intro x hx
    have hxR : ‖x‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hR hx
    have hxn : ‖a n • x‖ < b.rIn := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (ha n)]
      change ((n : ℝ) + 1)⁻¹ * ‖x‖ < 1
      rw [mul_comm, ← div_eq_mul_inv]
      apply (div_lt_one (by positivity : 0 < (n : ℝ) + 1)).mpr
      have hnR : R < (n : ℝ) := (le_max_right 0 R).trans_lt hn
      linarith
    have heq : (b : E → ℝ) =ᶠ[𝓝 (a n • x)] (fun _ => 1) :=
      b.eventuallyEq_one_of_mem_ball (by simpa only [mem_ball, dist_zero_right] using hxn)
    exact heq.comp_tendsto
      (show Tendsto (fun y : E => a n • y) (𝓝 x) (𝓝 (a n • x)) from
        (continuous_id.const_smul (a n)).tendsto x)
/-- Euclidean smooth compact cutoffs with values in [0,1], gradient bound
C/(n+1), and eventual equality to one near every point of each compact set. -/
theorem exists_expanding_smooth_cutoffs :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ χ : ℕ → E → ℝ,
      (∀ n, ContDiff ℝ ∞ (χ n) ∧ HasCompactSupport (χ n)) ∧
      (∀ n x, χ n x ∈ Icc (0 : ℝ) 1) ∧
      (∀ n x, ‖fderiv ℝ (χ n) x‖ ≤ C / ((n : ℝ) + 1)) ∧
      (∀ K : Set E, IsCompact K → ∀ᶠ n in atTop,
        ∀ x ∈ K, χ n =ᶠ[𝓝 x] (fun _ => 1)) := by
  obtain ⟨C, hC, χ, hs, hr, hd, he⟩ := exists_expanding_smooth_cutoffs_all_derivatives (E := E)
  refine ⟨C 1, hC 1, χ, hs, hr, ?_, he⟩
  intro n x
  simpa only [norm_iteratedFDeriv_one, pow_one] using hd 1 n x

end RicciFlow.Analysis.Calculus
