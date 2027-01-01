/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A hyperbolic minimization formula

For `‖b‖ < a`, the function `c ↦ a * √(1 + ‖c‖²) - ⟪b, c⟫` has the unique
minimizer `(√(a² - ‖b‖²))⁻¹ • b`. The formula and its continuous dependence are
valid in any real inner product space, without a completeness or dimension assumption.

This is the finite-dimensional minimization used in Bamler--Kleiner,
*Ricci flow and contractibility of spaces of metrics*, Lemma 9.2 (arXiv:1909.08710v1).
The geometric construction of the coefficients and developing maps is separate.
-/

open scoped InnerProductSpace

namespace HyperbolicMinimization

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The objective in the hyperbolic minimization formula. -/
noncomputable def objective (a : ℝ) (b c : V) : ℝ :=
  a * Real.sqrt (1 + ‖c‖ ^ 2) - ⟪b, c⟫_ℝ

/-- The explicit minimizer on the cone `‖b‖ < a`. -/
noncomputable def minimizer (a : ℝ) (b : V) : V :=
  (Real.sqrt (a ^ 2 - ‖b‖ ^ 2))⁻¹ • b

omit [InnerProductSpace ℝ V] in
private theorem discriminant_pos {a : ℝ} {b : V} (h : ‖b‖ < a) :
    0 < a ^ 2 - ‖b‖ ^ 2 := by
  have hb := norm_nonneg b
  nlinarith

omit [InnerProductSpace ℝ V] in
/-- The minimum value is strictly positive on the admissible coefficient cone. -/
theorem minimum_pos {a : ℝ} {b : V} (h : ‖b‖ < a) :
    0 < Real.sqrt (a ^ 2 - ‖b‖ ^ 2) :=
  Real.sqrt_pos.2 (discriminant_pos h)

omit [InnerProductSpace ℝ V] in
private theorem augmented_norm {a : ℝ} {b : V} (h : ‖b‖ < a) :
    ‖WithLp.toLp 2 (b, Real.sqrt (a ^ 2 - ‖b‖ ^ 2))‖ = a := by
  have ha : 0 < a := lt_of_le_of_lt (norm_nonneg b) h
  have hs := Real.sq_sqrt (le_of_lt (discriminant_pos h))
  have hn := WithLp.prod_norm_sq_eq_of_L2
    (WithLp.toLp 2 (b, Real.sqrt (a ^ 2 - ‖b‖ ^ 2)))
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs] at hn
  nlinarith [norm_nonneg (WithLp.toLp 2 (b, Real.sqrt (a ^ 2 - ‖b‖ ^ 2)))]

omit [InnerProductSpace ℝ V] in
private theorem graph_norm (c : V) :
    ‖WithLp.toLp 2 (c, (1 : ℝ))‖ = Real.sqrt (1 + ‖c‖ ^ 2) := by
  have hs := Real.sq_sqrt (show 0 ≤ 1 + ‖c‖ ^ 2 by positivity)
  have hn := WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (c, (1 : ℝ)))
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_one, one_pow] at hn
  nlinarith [norm_nonneg (WithLp.toLp 2 (c, (1 : ℝ))),
    Real.sqrt_nonneg (1 + ‖c‖ ^ 2)]

/-- The sharp global lower bound. -/
theorem lower_bound {a : ℝ} {b : V} (h : ‖b‖ < a) (c : V) :
    Real.sqrt (a ^ 2 - ‖b‖ ^ 2) ≤ objective a b c := by
  have hcs := real_inner_le_norm
    (WithLp.toLp 2 (b, Real.sqrt (a ^ 2 - ‖b‖ ^ 2)))
    (WithLp.toLp 2 (c, (1 : ℝ)))
  rw [augmented_norm h, graph_norm] at hcs
  simp only [WithLp.prod_inner_apply, RCLike.inner_apply, conj_trivial] at hcs
  unfold objective
  linarith

/-- Equality in the sharp bound occurs exactly at the explicit minimizer. -/
theorem eq_minimum_iff {a : ℝ} {b c : V} (h : ‖b‖ < a) :
    objective a b c = Real.sqrt (a ^ 2 - ‖b‖ ^ 2) ↔ c = minimizer a b := by
  let d := Real.sqrt (a ^ 2 - ‖b‖ ^ 2)
  let u := WithLp.toLp 2 (b, d)
  let v := WithLp.toLp 2 (c, (1 : ℝ))
  have hd : 0 < d := minimum_pos h
  have ha : 0 < a := lt_of_le_of_lt (norm_nonneg b) h
  have hu : ‖u‖ = a := augmented_norm h
  have hv : ‖v‖ = Real.sqrt (1 + ‖c‖ ^ 2) := graph_norm c
  have hu0 : u ≠ 0 := by
    intro hz
    have : a = 0 := by simpa [hz] using hu.symm
    exact ha.ne' this
  have heq : objective a b c = d ↔ ⟪u, v⟫_ℝ = ‖u‖ * ‖v‖ := by
    rw [hu, hv]
    simp only [u, v, WithLp.prod_inner_apply, RCLike.inner_apply, conj_trivial]
    unfold objective
    constructor <;> intro hh <;> linarith
  change objective a b c = d ↔ c = d⁻¹ • b
  have hcs : ⟪u, v⟫_ℝ = ‖u‖ * ‖v‖ ↔ (‖v‖ / ‖u‖) • u = v := by
    simpa using (inner_eq_norm_mul_iff_div (𝕜 := ℝ) (y := v) hu0)
  rw [heq, hcs]
  constructor
  · intro he
    have hf := congrArg WithLp.fst he
    have hs := congrArg WithLp.snd he
    simp only [WithLp.smul_fst, WithLp.smul_snd, smul_eq_mul] at hf hs
    have hr : ‖v‖ / ‖u‖ = d⁻¹ := by
      apply (mul_right_cancel₀ hd.ne')
      rw [inv_mul_cancel₀ hd.ne']
      exact hs
    exact (hr ▸ hf).symm
  · intro hc
    have hvu : v = d⁻¹ • u := by
      apply (WithLp.ofLp_injective 2)
      apply Prod.ext
      · simpa only [v, u, WithLp.ofLp_toLp, WithLp.ofLp_smul, Prod.smul_fst] using hc
      · simp [v, u, hd.ne']
    have hratio : ‖v‖ / ‖u‖ = d⁻¹ := by
      rw [hvu, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hd), hu,
        mul_div_cancel_right₀ _ ha.ne']
    rw [hratio, ← hvu]

/-- Evaluation at the minimizer gives the sharp minimum value. -/
theorem objective_minimizer {a : ℝ} {b : V} (h : ‖b‖ < a) :
    objective a b (minimizer a b) = Real.sqrt (a ^ 2 - ‖b‖ ^ 2) :=
  (eq_minimum_iff h).2 rfl

/-- The formula is a global minimizer. -/
theorem isMinOn_minimizer {a : ℝ} {b : V} (h : ‖b‖ < a) :
    IsMinOn (objective a b) Set.univ (minimizer a b) := by
  rw [isMinOn_univ_iff]
  intro c
  rw [objective_minimizer h]
  exact lower_bound h c

/-- Every global minimizer is the point supplied by the formula. -/
theorem isMinOn_iff {a : ℝ} {b c : V} (h : ‖b‖ < a) :
    IsMinOn (objective a b) Set.univ c ↔ c = minimizer a b := by
  constructor
  · intro hc
    apply (eq_minimum_iff h).1
    apply le_antisymm
    · simpa only [objective_minimizer h] using
        (isMinOn_univ_iff.1 hc (minimizer a b))
    · exact lower_bound h c
  · rintro rfl
    exact isMinOn_minimizer h

/-- The minimizer depends continuously on the coefficients throughout the open cone. -/
theorem continuousOn_minimizer :
    ContinuousOn (fun p : ℝ × V ↦ minimizer p.1 p.2) {p | ‖p.2‖ < p.1} := by
  unfold minimizer
  apply ContinuousOn.smul
  · apply ContinuousOn.inv₀
    · exact ((continuous_fst.pow 2).sub (continuous_snd.norm.pow 2)).sqrt.continuousOn
    · intro p hp
      exact (minimum_pos hp).ne'
  · exact continuous_snd.continuousOn

/-- The same continuity statement with the admissible coefficient cone as its domain. -/
theorem continuous_minimizer :
    Continuous (fun p : {p : ℝ × V // ‖p.2‖ < p.1} ↦ minimizer p.1.1 p.1.2) :=
  continuousOn_iff_continuous_domRestrict.1 continuousOn_minimizer

end HyperbolicMinimization
