/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Complex.Order

/-! # Positivity of the blow-up potential on the exceptional curve

Source: DG Stacks, *Kähler potentials*,
`/complex-geometry/kahler-geometry/kahler-potentials.html`: section `#exceptional-curve`
("Keep positive area on the exceptional curve") with its fold-out answer
`#blow-up-hessian-answer`, and the fold-out exercise `#blow-up` in section `#projective-space`.

In the chart `(s, t)` of the blow-up of the origin of `ℂ²`, the blow-down map is
`π₁(s, t) = (s, s t)` and the projection to the line is `π₂(s, t) = t`. A local potential for
`π₁^* ω₀ + ε π₂^* ω_FS` is
`Φ(s, t) = ½ |s|² (1 + |t|²) + ε log (1 + |t|²)`.
Write `T = 1 + |t|²`. The complex Hessian of the first summand is `½ Jᴴ J`, where
`J = [[1, 0], [t, s]]` is the complex Jacobian of `π₁`, because `½ (|z¹|² + |z²|²)` has
Hessian `½ I`. The complex Hessian of `ε log T` has the single entry `ε / T²` in the `t t̄`
position. In this file these are taken as the *definition* of the matrix `blowupHessian ε s t`;
the differentiation of `Φ` itself is not formalized here. The matrix is indexed so that
`star v ⬝ᵥ (M *ᵥ v) = ∑ Φ_{j k̄} v^j v̄^k` for `v = (v^s, v^t)`; its `(0, 1)` entry is
`Φ_{t s̄} = t̄ s / 2`.

What is proved, for real `ε` and complex `s, t`:
* the entries: `M₀₀ = T / 2`, `M₁₁ = |s|² / 2 + ε / T²`, `M₀₁ = t̄ s / 2`, `M₁₀ = s̄ t / 2`;
  at `s = 0` the off-diagonal entries vanish and `M₁₁ = ε / T²`; `M` is Hermitian;
* the quadratic form: `v̄ᵀ M v = (|v^s|² + |t v^s + s v^t|²) / 2 + ε |v^t|² / T²`, a real
  number. The two summands are the pullbacks by `π₁` and by `π₂`;
* positivity for `ε > 0`: the form is positive on every nonzero `v`, and `M` is positive
  definite (`Matrix.PosDef` for the order of `ComplexOrder`). This is the page's argument:
  a vector killed by both terms has `v^t = 0` (from `π₂`) and then `v^s = 0` (from the first
  component of `π₁`);
* the determinant: `det M = |s|² / 4 + ε / (2 T)`, positive for `ε > 0`;
* degeneracy: for `ε ≤ 0` and `s = 0` the matrix is not positive definite; for `ε = 0`, `s = 0`
  the form vanishes on `∂_t = (0, 1)`, which `dπ₁` kills on the exceptional curve; and for
  `ε ≥ 0`, `M` is positive definite exactly when `ε > 0` or `s ≠ 0`.

Not proved here: that `blowupHessian ε s t` is the complex Hessian of `Φ`, the gluing of the
two charts, closedness of the form, and the area `2 π ε` of the exceptional curve.
-/

namespace RicciFlow.Complex.BlowupPotentialPositivity

open Matrix ComplexOrder

/-- The complex Jacobian `J = [[1, 0], [t, s]]` of the blow-down map `π₁(s, t) = (s, s t)`:
row `i` lists the `s`- and `t`-derivatives of the `i`-th component. At `s = 0` its second
column vanishes, so `J` kills `∂_t` on the exceptional curve. -/
def blowdownJacobian (s t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; t, s]

/-- The complex Hessian matrix of the blow-up potential
`Φ(s, t) = ½ |s|² (1 + |t|²) + ε log (1 + |t|²)` at `(s, t)`, written as
`½ Jᴴ J + diag(0, ε / (1 + |t|²)²)`. The first term is the pullback by `π₁` of the Euclidean
Hessian `½ I`; the second is `ε` times the Fubini–Study Hessian of `log (1 + |t|²)`, pulled back
by `π₂(s, t) = t`. Here `ε` is any real number; positivity results assume `ε > 0` or `ε ≥ 0`
explicitly. That this matrix equals the Hessian of `Φ` is not proved here. -/
noncomputable def blowupHessian (ε : ℝ) (s t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • ((blowdownJacobian s t)ᴴ * blowdownJacobian s t) +
    !![0, 0; 0, ((ε / (1 + Complex.normSq t) ^ 2 : ℝ) : ℂ)]

/-- The matrix `blowupHessian ε s t` written entry by entry, with `T = 1 + |t|²`:
`[[T / 2, t̄ s / 2], [s̄ t / 2, |s|² / 2 + ε / T²]]`. -/
theorem blowupHessian_eq (ε : ℝ) (s t : ℂ) :
    blowupHessian ε s t =
      !![(((1 + Complex.normSq t) / 2 : ℝ) : ℂ), starRingEnd ℂ t * s / 2;
        starRingEnd ℂ s * t / 2,
        ((Complex.normSq s / 2 + ε / (1 + Complex.normSq t) ^ 2 : ℝ) : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [blowupHessian, blowdownJacobian, Matrix.add_apply, Matrix.smul_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one, Complex.star_def, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
      Fin.isValue, map_one, map_zero] <;>
    push_cast <;> (try simp only [← Complex.mul_conj]) <;> ring

/-- The entries of the blow-up Hessian (`#blow-up-hessian-answer`), with `T = 1 + |t|²`:
`M₀₀ = T / 2` (the `s s̄` entry), `M₁₁ = |s|² / 2 + ε / T²` (the `t t̄` entry), and the mixed
entries `M₀₁ = t̄ s / 2`, `M₁₀ = s̄ t / 2`. The diagonal entries are real. No hypothesis on
`ε`. -/
theorem blowupHessian_entries (ε : ℝ) (s t : ℂ) :
    blowupHessian ε s t 0 0 = (((1 + Complex.normSq t) / 2 : ℝ) : ℂ) ∧
    blowupHessian ε s t 1 1 =
      ((Complex.normSq s / 2 + ε / (1 + Complex.normSq t) ^ 2 : ℝ) : ℂ) ∧
    blowupHessian ε s t 0 1 = starRingEnd ℂ t * s / 2 ∧
    blowupHessian ε s t 1 0 = starRingEnd ℂ s * t / 2 := by
  rw [blowupHessian_eq]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- On the exceptional curve `s = 0` (`#blow-up-hessian-answer`): the `s s̄` entry is
`(1 + |t|²) / 2`, the `t t̄` entry is only the Fubini–Study contribution `ε / (1 + |t|²)²`,
and the mixed entries vanish because each carries a factor `s` or `s̄`. No hypothesis on
`ε`. -/
theorem blowupHessian_entries_exceptional (ε : ℝ) (t : ℂ) :
    blowupHessian ε 0 t 0 0 = (((1 + Complex.normSq t) / 2 : ℝ) : ℂ) ∧
    blowupHessian ε 0 t 1 1 = ((ε / (1 + Complex.normSq t) ^ 2 : ℝ) : ℂ) ∧
    blowupHessian ε 0 t 0 1 = 0 ∧ blowupHessian ε 0 t 1 0 = 0 := by
  obtain ⟨h00, h11, h01, h10⟩ := blowupHessian_entries ε 0 t
  refine ⟨h00, ?_, ?_, ?_⟩
  · rw [h11, Complex.normSq_zero, zero_div, zero_add]
  · rw [h01, mul_zero, zero_div]
  · rw [h10, map_zero, zero_mul, zero_div]

/-- The blow-up Hessian is Hermitian: `Mᴴ = M`, for every real `ε`. -/
theorem blowupHessian_isHermitian (ε : ℝ) (s t : ℂ) : (blowupHessian ε s t).IsHermitian := by
  rw [blowupHessian_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_comm]

/-- The quadratic form of the blow-up Hessian (`#exceptional-curve`). For a complex tangent
vector `v = (v^s, v^t)` and `T = 1 + |t|²`,
`v̄ᵀ M v = (|v^s|² + |t v^s + s v^t|²) / 2 + ε |v^t|² / T²`,
a real number. The first term is `½ |J v|²`, the pullback by `π₁` of the Euclidean form; the
second is `ε` times the pullback by `π₂` of the Fubini–Study form. No hypothesis on `ε`. -/
theorem blowupHessian_quadraticForm (ε : ℝ) (s t : ℂ) (v : Fin 2 → ℂ) :
    star v ⬝ᵥ (blowupHessian ε s t *ᵥ v) =
      (((Complex.normSq (v 0) + Complex.normSq (t * v 0 + s * v 1)) / 2 +
        ε * Complex.normSq (v 1) / (1 + Complex.normSq t) ^ 2 : ℝ) : ℂ) := by
  rw [blowupHessian_eq]
  simp only [dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply, Complex.star_def,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  push_cast
  simp only [← Complex.mul_conj, map_add, map_mul]
  ring

/-- The real expression of `blowupHessian_quadraticForm` is positive on `v ≠ 0` when `ε ≥ 0`
and either `ε > 0` or `s ≠ 0`. If `v^t ≠ 0` and `ε > 0`, the Fubini–Study term is positive. If
`v^t ≠ 0` and `v^s = 0` with `s ≠ 0`, the `π₁` term `|s v^t|² / 2` is positive. If `v^s ≠ 0`,
the term `|v^s|² / 2` is positive. The hypothesis `ε ≥ 0` makes the last term nonnegative. -/
private theorem form_pos {ε : ℝ} (hε : 0 ≤ ε) (s t : ℂ) {v : Fin 2 → ℂ} (hv : v ≠ 0)
    (h : 0 < ε ∨ s ≠ 0) :
    0 < (Complex.normSq (v 0) + Complex.normSq (t * v 0 + s * v 1)) / 2 +
        ε * Complex.normSq (v 1) / (1 + Complex.normSq t) ^ 2 := by
  have hT : 0 < (1 + Complex.normSq t) ^ 2 := by
    have := Complex.normSq_nonneg t
    positivity
  have h0' := Complex.normSq_nonneg (v 0)
  have h1' := Complex.normSq_nonneg (t * v 0 + s * v 1)
  have h2' : 0 ≤ ε * Complex.normSq (v 1) / (1 + Complex.normSq t) ^ 2 :=
    div_nonneg (mul_nonneg hε (Complex.normSq_nonneg _)) hT.le
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := by
      intro h1
      exact hv (funext fun i => by fin_cases i <;> simp [h0, h1])
    rcases h with hεp | hs
    · have : 0 < ε * Complex.normSq (v 1) / (1 + Complex.normSq t) ^ 2 :=
        div_pos (mul_pos hεp (Complex.normSq_pos.2 h1)) hT
      linarith
    · have : 0 < Complex.normSq (t * v 0 + s * v 1) := by
        rw [h0, mul_zero, zero_add]
        exact Complex.normSq_pos.2 (mul_ne_zero hs h1)
      linarith
  · have := Complex.normSq_pos.2 h0
    linarith

/-- Positivity of the real part of the quadratic form for `ε > 0` (`#exceptional-curve`): for
every nonzero `v`, `0 < Re (v̄ᵀ M v)`. A vector on which the form vanishes is killed by both
projections: `π₂` forces `v^t = 0` and then the first component of `π₁` forces `v^s = 0`. -/
theorem blowupHessian_quadraticForm_re_pos {ε : ℝ} (hε : 0 < ε) (s t : ℂ) {v : Fin 2 → ℂ}
    (hv : v ≠ 0) : 0 < (star v ⬝ᵥ (blowupHessian ε s t *ᵥ v)).re := by
  rw [blowupHessian_quadraticForm, Complex.ofReal_re]
  exact form_pos hε.le s t hv (Or.inl hε)

/-- Positive definiteness from the real form: for `ε ≥ 0`, if `ε > 0` or `s ≠ 0` then `M` is
positive definite. The quadratic form is the real number of `blowupHessian_quadraticForm`, so
its positivity in the order of `ComplexOrder` is positivity of that real number. -/
private theorem posDef_of_or {ε : ℝ} (hε : 0 ≤ ε) (s t : ℂ) (h : 0 < ε ∨ s ≠ 0) :
    (blowupHessian ε s t).PosDef :=
  PosDef.of_dotProduct_mulVec_pos (blowupHessian_isHermitian ε s t) fun v hv => by
    rw [blowupHessian_quadraticForm]
    exact Complex.zero_lt_real.2 (form_pos hε s t hv h)

/-- For `ε > 0` the blow-up Hessian is positive definite at every point `(s, t)` of the chart,
including the exceptional curve `s = 0` (`#exceptional-curve`: the sum
`π₁^* ω₀ + ε π₂^* ω_FS` is positive). `Matrix.PosDef` is taken in the order of
`ComplexOrder`: `M` is Hermitian and `0 < v̄ᵀ M v`, a real positive number, for `v ≠ 0`. -/
theorem blowupHessian_posDef {ε : ℝ} (hε : 0 < ε) (s t : ℂ) :
    (blowupHessian ε s t).PosDef :=
  posDef_of_or hε.le s t (Or.inl hε)

/-- Without the Fubini–Study term (`ε = 0`), on the exceptional curve `s = 0` the form vanishes
on `∂_t = (0, 1)` (fold-out `#blow-up` in section `#projective-space`): the blow-down map
kills `∂_t` there. -/
theorem blowupHessian_quadraticForm_exceptional_eq_zero (t : ℂ) :
    star ![(0 : ℂ), 1] ⬝ᵥ (blowupHessian 0 0 t *ᵥ ![0, 1]) = 0 := by
  rw [blowupHessian_quadraticForm]
  simp

/-- For `ε ≤ 0` the blow-up Hessian is not positive definite at a point `(0, t)` of the
exceptional curve: on `∂_t = (0, 1)` the form equals `ε / (1 + |t|²)² ≤ 0`. The case `ε = 0`
is the degeneracy of `π₁^* ω₀` there; for `ε < 0` the form is negative. -/
theorem not_posDef_blowupHessian_exceptional {ε : ℝ} (hε : ε ≤ 0) (t : ℂ) :
    ¬ (blowupHessian ε 0 t).PosDef := by
  intro h
  have hpos := h.dotProduct_mulVec_pos (x := ![0, 1]) (by simp)
  rw [blowupHessian_quadraticForm, Complex.zero_lt_real] at hpos
  have hT : 0 < (1 + Complex.normSq t) ^ 2 := by
    have := Complex.normSq_nonneg t
    positivity
  have key : ε * Complex.normSq (1 : ℂ) / (1 + Complex.normSq t) ^ 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by simpa using hε) hT.le
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_mul, add_zero,
    Complex.normSq_zero, zero_add, zero_div] at hpos
  linarith

/-- For `ε ≥ 0` the blow-up Hessian is positive definite exactly when `ε > 0` or `s ≠ 0`:
without the Fubini–Study term, positivity fails only on the exceptional curve, where `π₁` is
not immersive. -/
theorem blowupHessian_posDef_iff {ε : ℝ} (hε : 0 ≤ ε) (s t : ℂ) :
    (blowupHessian ε s t).PosDef ↔ 0 < ε ∨ s ≠ 0 := by
  refine ⟨fun h => ?_, posDef_of_or hε s t⟩
  by_contra hc
  have hε0 : ε = 0 := le_antisymm (not_lt.mp fun h' => hc (Or.inl h')) hε
  have hs0 : s = 0 := not_not.mp fun h' => hc (Or.inr h')
  subst hε0 hs0
  exact not_posDef_blowupHessian_exceptional le_rfl t h

/-- The determinant of the blow-up Hessian, for every real `ε`:
`det M = |s|² / 4 + ε / (2 (1 + |t|²))`. The cross term `|t|² |s|² / 4` cancels against part
of `(1 + |t|²) |s|² / 4`. -/
theorem blowupHessian_det (ε : ℝ) (s t : ℂ) :
    (blowupHessian ε s t).det =
      ((Complex.normSq s / 4 + ε / (2 * (1 + Complex.normSq t)) : ℝ) : ℂ) := by
  have hT : (1 + (Complex.normSq t : ℂ)) ≠ 0 := by
    exact_mod_cast (ne_of_gt (by linarith [Complex.normSq_nonneg t]) :
      (1 + Complex.normSq t) ≠ 0)
  have hcross : starRingEnd ℂ t * s / 2 * (starRingEnd ℂ s * t / 2) =
      (Complex.normSq t : ℂ) * Complex.normSq s / 4 := by
    rw [← Complex.mul_conj, ← Complex.mul_conj]
    ring
  rw [blowupHessian_eq, det_fin_two_of, hcross]
  push_cast
  field_simp
  ring

/-- For `ε > 0` the determinant of the blow-up Hessian has positive real part: `|s|² / 4 ≥ 0`
and `ε / (2 (1 + |t|²)) > 0`. (Its imaginary part is zero by `blowupHessian_det`.) -/
theorem blowupHessian_det_re_pos {ε : ℝ} (hε : 0 < ε) (s t : ℂ) :
    0 < (blowupHessian ε s t).det.re := by
  rw [blowupHessian_det, Complex.ofReal_re]
  have hs := Complex.normSq_nonneg s
  have hT : 0 < 2 * (1 + Complex.normSq t) := by
    have := Complex.normSq_nonneg t
    positivity
  have := div_pos hε hT
  linarith

end RicciFlow.Complex.BlowupPotentialPositivity
