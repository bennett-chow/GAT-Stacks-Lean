/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted isolated check for the Chow–Lu exceptional-fiber proof.
-/
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Algebra.Polynomial.BigOperators

/-! # Polynomial growth on a complex line with finitely many points removed

The line and its finite exceptional set may vary. Only the integer degree
bound has to be fixed when this is used for interpolation.
-/

open Set Filter Metric Polynomial
open scoped Topology

namespace MMPCheck

/-- Fill each omitted value by its punctured limit. Restrict to a ball
excluding all the other omitted points when applying removability. -/
theorem fill_finite_punctures (S : Set ℂ) (hS : S.Finite) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f Sᶜ) (C : ℝ) (hC : 0 ≤ C) (N : ℕ)
    (hg : ∀ z ∉ S, ‖f z‖ ≤ C * (1 + ‖z‖) ^ N) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ EqOn F f Sᶜ := by
  classical
  let F (z : ℂ) := if z ∈ S then limUnder (𝓝[≠] z) f else f z
  have he : EqOn F f Sᶜ := fun _ hz => ite_eq_right hz
  refine ⟨F, ?_, he⟩
  intro c
  by_cases hc : c ∈ S
  · let U := ball c 1 ∩ (S \ {c})ᶜ
    have hU : U ∈ 𝓝 c := inter_mem (ball_mem_nhds _ zero_lt_one)
      ((hS.sdiff.isClosed.isOpen_compl).mem_nhds (by simp))
    have sub : U \ {c} ⊆ Sᶜ := fun z hz hzS => hz.1.2 ⟨hzS, hz.2⟩
    have hb : BddAbove (norm ∘ f '' (U \ {c})) := by
      refine ⟨C * (2 + ‖c‖) ^ N, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      refine (hg z (sub hz)).trans (mul_le_mul_of_nonneg_left ?_ hC)
      apply pow_le_pow_left₀ (by positivity)
      have hdist : ‖z - c‖ < 1 := mem_ball_iff_norm.mp hz.1.1
      linarith [norm_sub_norm_le z c]
    have hd := Complex.differentiableOn_update_limUnder_of_bddAbove hU (hf.mono sub) hb
    apply (hd.differentiableAt hU).congr_of_eventuallyEq
    filter_upwards [hU] with z hz
    by_cases e : z = c
    · subst z
      simp [F, hc]
    · rw [Function.update_of_ne e]
      exact he (sub ⟨hz, e⟩)
  · have hU := hS.isClosed.isOpen_compl.mem_nhds hc
    exact (hf.differentiableAt hU).congr_of_eventuallyEq
      (Filter.eventually_of_mem hU fun _ hz => he hz)

/-- The Cauchy estimate on large circles forces every derivative above
the growth exponent to vanish at the origin. -/
private theorem vanishing_high_derivatives (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (C : ℝ) (N : ℕ) (hg : ∀ᶠ R : ℝ in atTop, ∀ z ∈ sphere (0 : ℂ) R, ‖F z‖ ≤ C * R ^ N)
    (n : ℕ) (hn : N < n) : iteratedDeriv n F 0 = 0 := by
  have ht : Tendsto (fun R : ℝ => n.factorial * C / R ^ (n - N)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (Nat.sub_pos_of_lt hn).ne')
  apply norm_le_zero_iff.mp
  refine le_of_tendsto_of_tendsto tendsto_const_nhds ht ?_
  filter_upwards [hg, eventually_gt_atTop (0 : ℝ)] with R hR hpos
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hpos
    hF.diffContOnCl hR
  refine h.trans_eq ?_
  conv => lhs; rhs; rw [← Nat.sub_add_cancel hn.le, pow_add]
  rw [← mul_assoc, mul_div_mul_right _ _ (pow_ne_zero _ hpos.ne')]

/-- Entire functions with growth exponent N have a Taylor polynomial
of degree at most N even when the constant depends on the line. -/
theorem polynomial_of_finite_punctures (S : Set ℂ) (hS : S.Finite) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f Sᶜ) (C : ℝ) (hC : 0 ≤ C) (N : ℕ)
    (hg : ∀ z ∉ S, ‖f z‖ ≤ C * (1 + ‖z‖) ^ N) :
    ∃ p : ℂ[X], p.natDegree ≤ N ∧ ∀ z ∉ S, p.eval z = f z := by
  obtain ⟨F, hF, he⟩ := fill_finite_punctures S hS f hf C hC N hg
  obtain ⟨B, hB⟩ := (hS.image norm).bddAbove
  have hlarge : ∀ᶠ R : ℝ in atTop, ∀ z ∈ sphere (0 : ℂ) R,
      ‖F z‖ ≤ C * 2 ^ N * R ^ N := by
    filter_upwards [eventually_gt_atTop B, eventually_ge_atTop (1 : ℝ)] with R hR hr
    intro z hz
    have hnorm : ‖z‖ = R := mem_sphere_zero_iff_norm.mp hz
    have hn : z ∉ S := fun h => hR.not_ge (hnorm ▸ hB (mem_image_of_mem norm h))
    rw [he hn, mul_assoc, ← mul_pow]
    exact (hg z hn).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) _) hC)
  let a := fun n : ℕ => (n.factorial : ℂ)⁻¹ * iteratedDeriv n F 0
  let I := Finset.range (N + 1)
  refine ⟨∑ n ∈ I, Polynomial.C (a n) * X ^ n, ?_, ?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro n hn
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hn))
  intro z hz
  rw [← he hz, ← Complex.taylorSeries_eq_of_entire' 0 z hF, eval_finsetSum]
  simp only [eval_mul, eval_C, eval_pow, eval_X, sub_zero]
  refine (tsum_eq_sum (s := I) ?_).symm
  intro n hn
  have lt : N < n := Nat.le_of_not_gt (fun h => hn (Finset.mem_range.mpr h))
  unfold a
  rw [vanishing_high_derivatives F hF _ N hlarge n lt, mul_zero, zero_mul]

end MMPCheck
