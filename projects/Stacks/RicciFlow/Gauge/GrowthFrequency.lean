/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # The growth lemma behind unique continuation for Dirac spinors

Source: Differential Geometry Stacks Project, gauge theory, unique continuation,
`growth.html` (sections *differentiate*, *errors*, *lemma*, *model*).

Let `E` be a real inner product space and let `B : E → E` be a bounded linear operator that
is **symmetric**: `⟪B x, y⟫ = ⟪x, B y⟫` for all `x, y`. Let `v` solve the perturbed
equation `v' = B v + f`. We use four quantities along the curve:

* the **mass** `H(t) = ‖v(t)‖²`;
* the **energy** `N(t) = ⟪B v(t), v(t)⟫`;
* the **frequency** `λ(t) = N(t) / H(t)`, the Rayleigh quotient of `B` at `v(t)`;
* the **defect** `z(t) = B v(t) - λ(t) v(t)`, so that `B v = λ v + z`.

The defect is orthogonal to `v` when `H ≠ 0`. Differentiating gives
`H' = 2 N + 2 ⟪f, v⟫`, `N' = 2 ⟪B v, B v + f⟫` (the symmetry of `B` makes the two terms of
the product rule equal), and the frequency identity `H λ' = 2 ‖z‖² + 2 ⟪z, f⟫`.

* If `f = 0` and `H > 0` on `[a, b]`, the frequency is nondecreasing, `(log H)' = 2 λ`, and
  for `t ∈ [a, b]` we get the one-slice lower bound `H(t) ≥ H(b) exp(-2 λ(b) (b - t))`.
* If `‖f‖ ≤ M ‖v‖` and `H > 0` on `[a, b]`, completing the square gives `λ' ≥ -M²/2`,
  while `(log H)' ≤ 2 λ + 2 M`, so
  `H(t) ≥ H(b) exp(-2 (λ(b) + M) (b - t) - (M²/2) (b - t)²)` for `t ∈ [a, b]`.

These bounds assume `H > 0` on all of `[a, b]` and give an explicit positive lower bound for
`H(t)` in terms of the single slice `b`. They are the quantitative step of the page's lemma
(if `H(a) = 0` then `H ≡ 0`); the continuation argument that removes the positivity
hypothesis is not proved here. Applying the lemma to the Dirac operator on spheres (where the
hypotheses come from the sphere calculation) is also not done here.

The model `E = ℝ²`, `B = diag(m, -m)`, `v(s) = 2^{-1/2} (e^{ms}, e^{-ms})` has
`H = cosh (2 m s)`, `λ = m tanh (2 m s)`, `‖z‖² / H = m² - λ²` and `λ' = 2 (m² - λ²)`.
-/

namespace RicciFlow.Gauge.GrowthFrequency

open scoped RealInnerProductSpace

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The mass `H(t) = ‖v(t)‖²` of a curve `v` in a real inner product space. -/
noncomputable def mass (v : ℝ → E) (t : ℝ) : ℝ := ‖v t‖ ^ 2

/-- The energy `N(t) = ⟪B v(t), v(t)⟫` of the curve `v` for the operator `B`. -/
noncomputable def energy (B : E →L[ℝ] E) (v : ℝ → E) (t : ℝ) : ℝ := ⟪B (v t), v t⟫

/-- The frequency `λ(t) = N(t) / H(t)`, the Rayleigh quotient of `B` at `v(t)`.
When `v(t) = 0` Lean's convention `x / 0 = 0` gives `λ(t) = 0`; every result below that uses
the frequency assumes `H(t) ≠ 0`. -/
noncomputable def frequency (B : E →L[ℝ] E) (v : ℝ → E) (t : ℝ) : ℝ := energy B v t / mass v t

/-- The defect `z(t) = B v(t) - λ(t) v(t)`, the part of `B v(t)` orthogonal to `v(t)`
(when `v(t) ≠ 0`); thus `B v = λ v + z`. -/
noncomputable def defect (B : E →L[ℝ] E) (v : ℝ → E) (t : ℝ) : E :=
  B (v t) - frequency B v t • v t

/-- **Mass derivative.** If `v' = B v + f` at `t`, then `H' = 2 N + 2 ⟪f, v⟫` at `t`.
No symmetry of `B` is needed here. -/
theorem hasDerivAt_mass {B : E →L[ℝ] E} {v f : ℝ → E} {t : ℝ}
    (hv : HasDerivAt v (B (v t) + f t) t) :
    HasDerivAt (mass v) (2 * energy B v t + 2 * ⟪f t, v t⟫) t := by
  have h := hv.norm_sq
  refine h.congr_deriv ?_
  rw [inner_add_right, energy, real_inner_comm (B (v t)), real_inner_comm (f t)]
  ring

/-- `‖v‖² = ⟪v, v⟫` written for the mass. -/
theorem mass_eq_inner (v : ℝ → E) (t : ℝ) : mass v t = ⟪v t, v t⟫ :=
  (real_inner_self_eq_norm_sq (v t)).symm

/-- The energy equals frequency times mass when the mass is nonzero. -/
theorem energy_eq_frequency_mul {B : E →L[ℝ] E} {v : ℝ → E} {t : ℝ} (hH : mass v t ≠ 0) :
    energy B v t = frequency B v t * mass v t := by
  rw [frequency, div_mul_cancel₀ _ hH]

/-- Inner product of the defect with a vector `w`: `⟪z, w⟫ = ⟪B v, w⟫ - λ ⟪v, w⟫`. -/
theorem inner_defect_left (B : E →L[ℝ] E) (v : ℝ → E) (t : ℝ) (w : E) :
    ⟪defect B v t, w⟫ = ⟪B (v t), w⟫ - frequency B v t * ⟪v t, w⟫ := by
  rw [defect, inner_sub_left, real_inner_smul_left]

/-- **The defect is orthogonal to `v`.** If `H(t) ≠ 0` then `⟪z(t), v(t)⟫ = 0`:
indeed `⟪B v - λ v, v⟫ = N - λ H = 0`. -/
theorem inner_defect_self {B : E →L[ℝ] E} {v : ℝ → E} {t : ℝ} (hH : mass v t ≠ 0) :
    ⟪defect B v t, v t⟫ = 0 := by
  rw [inner_defect_left, ← mass_eq_inner, ← energy, energy_eq_frequency_mul hH, sub_self]

/-- Squared norm of the defect: `‖z‖² = ‖B v‖² - 2 λ N + λ² H`. -/
theorem norm_defect_sq (B : E →L[ℝ] E) (v : ℝ → E) (t : ℝ) :
    ‖defect B v t‖ ^ 2 =
      ‖B (v t)‖ ^ 2 - 2 * frequency B v t * energy B v t
        + frequency B v t ^ 2 * mass v t := by
  rw [defect, norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs, energy, mass]
  ring

/-- **Energy derivative.** If `B` is symmetric and `v' = B v + f` at `t`, then
`N' = 2 ⟪B v, B v + f⟫`. The product rule gives `⟪B v', v⟫ + ⟪B v, v'⟫`, and symmetry
turns the first term into the second. -/
theorem hasDerivAt_energy {B : E →L[ℝ] E} {v f : ℝ → E} {t : ℝ}
    (hB : ∀ x y, ⟪B x, y⟫ = ⟪x, B y⟫)
    (hv : HasDerivAt v (B (v t) + f t) t) :
    HasDerivAt (energy B v) (2 * ⟪B (v t), B (v t) + f t⟫) t := by
  have hBv : HasDerivAt (fun s => B (v s)) (B (B (v t) + f t)) t :=
    B.hasFDerivAt.comp_hasDerivAt t hv
  have h := hBv.inner ℝ hv
  refine h.congr_deriv ?_
  rw [hB (B (v t) + f t) (v t), real_inner_comm (B (v t)) (B (v t) + f t)]
  ring

/-- **Frequency derivative.** If `B` is symmetric, `v' = B v + f` at `t` and `H(t) ≠ 0`, then
`λ' = (2 ‖z‖² + 2 ⟪z, f⟫) / H`, i.e. `H λ' = 2 ‖z‖² + 2 ⟪z, f⟫`. By the quotient rule
`H λ' = N' - λ H' = 2 ⟪z, v'⟫`, and `v' = λ v + z + f` with `z ⊥ v`. -/
theorem hasDerivAt_frequency {B : E →L[ℝ] E} {v f : ℝ → E} {t : ℝ}
    (hB : ∀ x y, ⟪B x, y⟫ = ⟪x, B y⟫)
    (hv : HasDerivAt v (B (v t) + f t) t) (hH : mass v t ≠ 0) :
    HasDerivAt (frequency B v)
      ((2 * ‖defect B v t‖ ^ 2 + 2 * ⟪defect B v t, f t⟫) / mass v t) t := by
  have h := (hasDerivAt_energy hB hv).div (hasDerivAt_mass hv) hH
  refine h.congr_deriv ?_
  have hN := energy_eq_frequency_mul (B := B) hH
  rw [norm_defect_sq, inner_defect_left, inner_add_right, real_inner_self_eq_norm_sq,
    real_inner_comm (f t) (v t)]
  rw [hN]
  field_simp
  ring

/-- A function with a nonnegative derivative at every point of `[a, b]` is monotone there. -/
theorem monotoneOn_Icc_of_hasDerivAt {g g' : ℝ → ℝ} {a b : ℝ}
    (hg : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t) (hpos : ∀ t ∈ Set.Icc a b, 0 ≤ g' t) :
    MonotoneOn g (Set.Icc a b) :=
  monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hg t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [(hg t (interior_subset ht)).deriv]; exact hpos t (interior_subset ht))

/-- **Square completion.** If `‖f‖ ≤ M ‖v‖` and `H > 0`, the frequency rate
`(2 ‖z‖² + 2 ⟪z, f⟫) / H` is at least `-M²/2`: with `q = ‖z‖ / ‖v‖`,
`2 q² - 2 M q = 2 (q - M/2)² - M²/2`, and `|⟪z, f⟫| ≤ ‖z‖ M ‖v‖`. -/
theorem neg_le_rate {B : E →L[ℝ] E} {v f : ℝ → E} {t M : ℝ}
    (hf : ‖f t‖ ≤ M * ‖v t‖) (hH : 0 < mass v t) :
    -(M ^ 2 / 2) ≤ (2 * ‖defect B v t‖ ^ 2 + 2 * ⟪defect B v t, f t⟫) / mass v t := by
  rw [le_div_iff₀ hH, mass]
  have h1 := abs_real_inner_le_norm (defect B v t) (f t)
  have h2 := neg_abs_le ⟪defect B v t, f t⟫
  have h3 := mul_le_mul_of_nonneg_left hf (norm_nonneg (defect B v t))
  nlinarith [sq_nonneg (‖defect B v t‖ - M * ‖v t‖ / 2)]

/-- **Frequency rate lower bound.** If `B` is symmetric, `v' = B v + f` at `t`,
`‖f(t)‖ ≤ M ‖v(t)‖` and `H(t) ≠ 0`, then `λ'(t) ≥ -M²/2`. -/
theorem neg_le_deriv_frequency {B : E →L[ℝ] E} {v f : ℝ → E} {t M : ℝ}
    (hB : ∀ x y, ⟪B x, y⟫ = ⟪x, B y⟫)
    (hv : HasDerivAt v (B (v t) + f t) t) (hf : ‖f t‖ ≤ M * ‖v t‖) (hH : mass v t ≠ 0) :
    -(M ^ 2 / 2) ≤ deriv (frequency B v) t := by
  rw [(hasDerivAt_frequency hB hv hH).deriv]
  exact neg_le_rate hf (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hH))

/-- **Almost monotone frequency.** If `B` is symmetric, `v' = B v + f`, `‖f‖ ≤ M ‖v‖` and
`H > 0` on `[a, b]`, then `λ(s) + (M²/2) s` is nondecreasing on `[a, b]`. -/
theorem monotoneOn_frequency_add {B : E →L[ℝ] E} {v f : ℝ → E} {a b M : ℝ}
    (hB : ∀ x y, ⟪B x, y⟫ = ⟪x, B y⟫)
    (hv : ∀ t ∈ Set.Icc a b, HasDerivAt v (B (v t) + f t) t)
    (hf : ∀ t ∈ Set.Icc a b, ‖f t‖ ≤ M * ‖v t‖)
    (hH : ∀ t ∈ Set.Icc a b, 0 < mass v t) :
    MonotoneOn (fun s => frequency B v s + M ^ 2 / 2 * s) (Set.Icc a b) := by
  refine monotoneOn_Icc_of_hasDerivAt (g' := fun t =>
    (2 * ‖defect B v t‖ ^ 2 + 2 * ⟪defect B v t, f t⟫) / mass v t + M ^ 2 / 2 * 1)
    (fun t ht => ?_) (fun t ht => ?_)
  · exact (hasDerivAt_frequency hB (hv t ht) (hH t ht).ne').add
      ((hasDerivAt_id t).const_mul _)
  · have := neg_le_rate (B := B) (hf t ht) (hH t ht)
    linarith

/-- **Monotone frequency.** If `B` is symmetric, `v' = B v` and `H > 0` on `[a, b]`, then
the frequency `λ` is nondecreasing on `[a, b]` (since `H λ' = 2 ‖z‖² ≥ 0`). -/
theorem monotoneOn_frequency {B : E →L[ℝ] E} {v : ℝ → E} {a b : ℝ}
    (hB : ∀ x y, ⟪B x, y⟫ = ⟪x, B y⟫)
    (hv : ∀ t ∈ Set.Icc a b, HasDerivAt v (B (v t)) t)
    (hH : ∀ t ∈ Set.Icc a b, 0 < mass v t) :
    MonotoneOn (frequency B v) (Set.Icc a b) := by
  have h := monotoneOn_frequency_add (f := 0) (M := 0) hB (by simpa using hv) (by simp) hH
  simpa using h

/-- **Logarithmic mass derivative.** If `v' = B v` at `t` and `H(t) ≠ 0`, then
`(log H)' = 2 λ` at `t`. -/
theorem hasDerivAt_log_mass {B : E →L[ℝ] E} {v : ℝ → E} {t : ℝ}
    (hv : HasDerivAt v (B (v t)) t) (hH : mass v t ≠ 0) :
    HasDerivAt (fun s => Real.log (mass v s)) (2 * frequency B v t) t := by
  have h := (hasDerivAt_mass (f := 0) (by simpa using hv)).log hH
  refine h.congr_deriv ?_
  simp only [Pi.zero_apply, inner_zero_left, mul_zero, add_zero, frequency]
  ring

/-- **One-slice lower bound with an error.** Let `B` be symmetric, `v' = B v + f`,
`‖f‖ ≤ M ‖v‖` and `H > 0` on `[a, b]`. Then for every `t ∈ [a, b]`,
`H(b) exp(-2 (λ(b) + M) (b - t) - (M²/2) (b - t)²) ≤ H(t)`.
Proof: `(log H)' = 2 λ + 2 ⟪f, v⟫ / H ≤ 2 λ + 2 M`, and `λ(s) ≤ λ(b) + (M²/2) (b - s)` by the
almost monotone frequency; integrate `(log H)'` from `t` to `b`. -/
theorem mass_lower_bound_of_error {B : E →L[ℝ] E} {v f : ℝ → E} {a b M : ℝ}
    (hB : ∀ x y, ⟪B x, y⟫ = ⟪x, B y⟫)
    (hv : ∀ t ∈ Set.Icc a b, HasDerivAt v (B (v t) + f t) t)
    (hf : ∀ t ∈ Set.Icc a b, ‖f t‖ ≤ M * ‖v t‖)
    (hH : ∀ t ∈ Set.Icc a b, 0 < mass v t) :
    ∀ t ∈ Set.Icc a b, mass v b *
      Real.exp (-2 * (frequency B v b + M) * (b - t) - M ^ 2 / 2 * (b - t) ^ 2) ≤ mass v t := by
  intro t ht
  have hb : b ∈ Set.Icc a b := ⟨ht.1.trans ht.2, le_rfl⟩
  have hmono := monotoneOn_frequency_add hB hv hf hH
  set c := 2 * frequency B v b + 2 * M
  -- `g s = c s - (M²/2) (b - s)² - log H(s)` is nondecreasing on `[a, b]`.
  have hg : MonotoneOn
      (fun s => c * s - M ^ 2 / 2 * (b - s) ^ 2 - Real.log (mass v s)) (Set.Icc a b) := by
    refine monotoneOn_Icc_of_hasDerivAt (g' := fun s => c * 1 - M ^ 2 / 2 *
      (2 * (b - s) * (0 - 1)) - (2 * energy B v s + 2 * ⟪f s, v s⟫) / mass v s)
      (fun s hs => ?_) (fun s hs => ?_)
    · have h1 := (hasDerivAt_id s).const_mul c
      have h2 := (((hasDerivAt_const s b).sub (hasDerivAt_id s)).pow 2).const_mul (M ^ 2 / 2)
      have h3 := (hasDerivAt_mass (hv s hs)).log (hH s hs).ne'
      refine ((h1.sub h2).sub h3).congr_deriv ?_
      simp only [Pi.sub_apply, id_eq, Nat.cast_ofNat]
      ring
    · have hHs := hH s hs
      have hlam := hmono hs hb hs.2
      have hN := energy_eq_frequency_mul (B := B) hHs.ne'
      have hfv : ⟪f s, v s⟫ ≤ M * mass v s := by
        rw [mass]
        nlinarith [real_inner_le_norm (f s) (v s), norm_nonneg (v s), hf s hs]
      have hq : (2 * energy B v s + 2 * ⟪f s, v s⟫) / mass v s
          ≤ 2 * frequency B v s + 2 * M := by
        rw [div_le_iff₀ hHs, hN]
        nlinarith
      simp only at hlam ⊢
      nlinarith
  have key := hg ht hb ht.2
  simp only [sub_self] at key
  have hHt := hH t ht
  have hHb := hH b hb
  rw [← Real.exp_log hHt, ← Real.exp_log hHb, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith

/-- **One-slice lower bound.** If `B` is symmetric, `v' = B v` and `H > 0` on `[a, b]`, then
for every `t ∈ [a, b]`, `H(b) exp(-2 λ(b) (b - t)) ≤ H(t)`. This is the case `f = 0`, `M = 0`
of `mass_lower_bound_of_error`: `(log H)' = 2 λ ≤ 2 λ(b)` on `[t, b]`. -/
theorem mass_lower_bound {B : E →L[ℝ] E} {v : ℝ → E} {a b : ℝ}
    (hB : ∀ x y, ⟪B x, y⟫ = ⟪x, B y⟫)
    (hv : ∀ t ∈ Set.Icc a b, HasDerivAt v (B (v t)) t)
    (hH : ∀ t ∈ Set.Icc a b, 0 < mass v t) :
    ∀ t ∈ Set.Icc a b, mass v b * Real.exp (-2 * frequency B v b * (b - t)) ≤ mass v t := by
  intro t ht
  have h := mass_lower_bound_of_error (f := 0) (M := 0) hB (by simpa using hv) (by simp) hH t ht
  convert h using 3
  ring

end Abstract

section Model

/-- The model operator `B = diag(m, -m)` on `ℝ²` (Euclidean). -/
noncomputable def modelB (m : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (Matrix.diagonal ![m, -m]))

/-- The model solution `v(s) = 2^{-1/2} (e^{ms}, e^{-ms})` of `v' = B v`. -/
noncomputable def modelV (m s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (Real.sqrt 2)⁻¹ • !₂[Real.exp (m * s), Real.exp (-(m * s))]

/-- The inner product on `ℝ²` in coordinates. -/
theorem inner_fin_two (x y : EuclideanSpace ℝ (Fin 2)) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- First coordinate of `B x`: `m x₀`. -/
theorem modelB_zero (m : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : modelB m x 0 = m * x 0 := by
  simp [modelB, Matrix.mulVec_diagonal]

/-- Second coordinate of `B x`: `-m x₁`. -/
theorem modelB_one (m : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : modelB m x 1 = -m * x 1 := by
  simp [modelB, Matrix.mulVec_diagonal]

/-- First coordinate of the model solution: `2^{-1/2} e^{ms}`. -/
theorem modelV_zero (m s : ℝ) : modelV m s 0 = (Real.sqrt 2)⁻¹ * Real.exp (m * s) := by
  simp [modelV]

/-- Second coordinate of the model solution: `2^{-1/2} e^{-ms}`. -/
theorem modelV_one (m s : ℝ) : modelV m s 1 = (Real.sqrt 2)⁻¹ * Real.exp (-(m * s)) := by
  simp [modelV]

/-- The model operator is symmetric. -/
theorem modelB_symm (m : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪modelB m x, y⟫ = ⟪x, modelB m y⟫ := by
  rw [inner_fin_two, inner_fin_two, modelB_zero, modelB_one, modelB_zero, modelB_one]
  ring

/-- The model curve solves `v' = B v`. -/
theorem modelV_hasDerivAt (m s : ℝ) : HasDerivAt (modelV m) (modelB m (modelV m s)) s := by
  have h0 := ((hasDerivAt_id s).const_mul m).exp
  have h1 := ((hasDerivAt_id s).const_mul m).neg.exp
  have h := ((h0.smul_const (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))).add
    (h1.smul_const (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)))).const_smul (Real.sqrt 2)⁻¹
  convert h using 1
  · funext x
    ext i
    fin_cases i <;> simp [modelV]
  · ext i
    fin_cases i
    · simp [modelB_zero, modelV_zero]
      ring
    · simp [modelB_one, modelV_one]
      ring

private theorem sqrt_two_inv_sq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

private theorem exp_mul_self_pos (m s : ℝ) :
    Real.exp (m * s) * Real.exp (m * s) = Real.exp (2 * m * s) := by
  rw [← Real.exp_add]
  ring_nf

private theorem exp_mul_self_neg (m s : ℝ) :
    Real.exp (-(m * s)) * Real.exp (-(m * s)) = Real.exp (-(2 * m * s)) := by
  rw [← Real.exp_add]
  ring_nf

/-- **Model mass.** `H(s) = cosh (2 m s)`. -/
theorem model_mass (m s : ℝ) : mass (modelV m) s = Real.cosh (2 * m * s) := by
  rw [mass_eq_inner, inner_fin_two, modelV_zero, modelV_one, Real.cosh_eq]
  linear_combination (Real.exp (m * s) * Real.exp (m * s) + Real.exp (-(m * s)) *
    Real.exp (-(m * s))) * sqrt_two_inv_sq + (1 / 2 : ℝ) * exp_mul_self_pos m s
    + (1 / 2 : ℝ) * exp_mul_self_neg m s

/-- **Model energy.** `N(s) = m sinh (2 m s)`. -/
theorem model_energy (m s : ℝ) :
    energy (modelB m) (modelV m) s = m * Real.sinh (2 * m * s) := by
  rw [energy, inner_fin_two, modelB_zero, modelB_one, modelV_zero, modelV_one, Real.sinh_eq]
  linear_combination m * (Real.exp (m * s) * Real.exp (m * s) - Real.exp (-(m * s)) *
    Real.exp (-(m * s))) * sqrt_two_inv_sq + (m / 2) * exp_mul_self_pos m s
    - (m / 2) * exp_mul_self_neg m s

/-- **Model frequency.** `λ(s) = m tanh (2 m s)`. -/
theorem model_frequency (m s : ℝ) :
    frequency (modelB m) (modelV m) s = m * Real.tanh (2 * m * s) := by
  rw [frequency, model_energy, model_mass, Real.tanh_eq_sinh_div_cosh]
  ring

/-- The model mass never vanishes. -/
theorem model_mass_ne_zero (m s : ℝ) : mass (modelV m) s ≠ 0 := by
  rw [model_mass]
  exact (Real.cosh_pos _).ne'

/-- **Model defect.** `‖z‖² / H = m² - λ²`: indeed `‖B v‖² = m² H` and `N = λ H`. -/
theorem model_defect (m s : ℝ) :
    ‖defect (modelB m) (modelV m) s‖ ^ 2 / mass (modelV m) s =
      m ^ 2 - frequency (modelB m) (modelV m) s ^ 2 := by
  have hH := model_mass_ne_zero m s
  have hBB : ‖modelB m (modelV m s)‖ ^ 2 = m ^ 2 * mass (modelV m) s := by
    rw [← real_inner_self_eq_norm_sq, mass_eq_inner, inner_fin_two, inner_fin_two, modelB_zero,
      modelB_one]
    ring
  rw [norm_defect_sq, hBB, energy_eq_frequency_mul hH]
  field_simp
  ring

/-- **Model frequency derivative.** `λ' = 2 (m² - λ²)`, from the frequency identity
`H λ' = 2 ‖z‖²` (here `f = 0`) and the model defect. -/
theorem model_hasDerivAt_frequency (m s : ℝ) :
    HasDerivAt (frequency (modelB m) (modelV m))
      (2 * (m ^ 2 - (m * Real.tanh (2 * m * s)) ^ 2)) s := by
  have h := hasDerivAt_frequency (f := 0) (modelB_symm m)
    (by simpa using modelV_hasDerivAt m s) (model_mass_ne_zero m s)
  refine h.congr_deriv ?_
  rw [Pi.zero_apply, inner_zero_right, mul_zero, add_zero, mul_div_assoc, model_defect,
    model_frequency]

end Model

end RicciFlow.Gauge.GrowthFrequency
