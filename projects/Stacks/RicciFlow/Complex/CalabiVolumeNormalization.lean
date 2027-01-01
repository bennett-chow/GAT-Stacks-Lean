/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.Basic

/-! # Scalar steps around the complex Monge–Ampère equation

Source: the Differential Geometry Stacks page
`complex-geometry/canonical-kahler-metrics/calabi-conjecture.html` (ricciflow.org), sections
`#volume-equation`, `#volume-normalization`, `#class-matters`, `#normalize-ricci-density`,
`#torus-curved-same-class-answer`, `#product`, `#negative-einstein-uniqueness`.

On a compact Kähler manifold `(M, ω)` of complex dimension `n`, a Kähler form
`ω_u = ω + dd^c u` in the class of `ω` solves the volume equation `ω_uⁿ = e^f ωⁿ`. In a
holomorphic chart this is the complex Monge–Ampère equation
`det(g_{j k̄} + u_{j k̄}) = e^f det(g_{j k̄})`. This file checks the finite-dimensional and
one-variable steps of the page. No manifold, form or Monge–Ampère equation appears here.

* Volume normalization (`#normalize-ricci-density`). For a finite positive measure `μ`
  (standing for `ωⁿ`) and an integrable `e^{f₀}`, the constant
  `c = log (μ(M) / ∫ e^{f₀} dμ)` gives `∫ e^{f₀ + c} dμ = μ(M)`:
  `integral_exp_add_log_ratio`.
* Determinant quotient (`#volume-normalization`, `#class-matters`). The quotient of the
  determinants of two Hermitian matrices does not change under a change of frame `P`, because
  `det(Pᴴ H P) = |det P|² det H`; for a diagonal matrix the quotient against the identity is
  `∏ λ_j`. Scaling by `a > 0` multiplies a determinant by `aⁿ` and adds the constant
  `n log a` to the log determinant.
* Products of Fubini–Study spheres (`#product`): `λ a = 2 = λ b` has a solution `λ` exactly
  when `a = b`.
* The flat torus (`#torus-curved-same-class-answer`). For `u = ε cos(2πx)`, the density
  `A = 1 + ½ u'' = 1 − 2π²ε cos(2πx)` is positive when `0 < 2π²ε < 1`, and
  `(log A)''(0) = 8π⁴ε / A(0) > 0`.
* The trace step (`#yau-theorem`): positive numbers with product `1` have sum at least `n`,
  with equality only when all equal `1`.
* Uniqueness for negative Einstein constant (`#negative-einstein-uniqueness`): eigenvalues in
  `(0, 1]` have nonpositive log product, so `−Λ w = log ∏ μ_j` with `Λ < 0` forces `w ≤ 0`.
-/

namespace RicciFlow.Complex.CalabiVolumeNormalization

open MeasureTheory

/-! ## Volume normalization -/

/-- **Volume normalization.** Let `μ` be a measure of finite positive total mass
`V = μ.real univ` (it stands for `ωⁿ`), and let `e^{f₀}` be `μ`-integrable. Put
`c = log (V / ∫ e^{f₀} dμ)`. Then `∫ e^{f₀ + c} dμ = V`.

The hypothesis `0 < V` makes `μ` nonzero, so `∫ e^{f₀} dμ > 0` (Mathlib's
`integral_exp_pos`, using integrability); then `e^c = V / ∫ e^{f₀} dμ`, and
`∫ e^{f₀ + c} dμ = e^c ∫ e^{f₀} dμ = V`. Since `c` is a constant, `dd^c (f₀ + c) = dd^c f₀`
(the second fact is not formalized here). -/
theorem integral_exp_add_log_ratio {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₀ : α → ℝ} (hμ : 0 < μ.real Set.univ)
    (hf : Integrable (fun x => Real.exp (f₀ x)) μ) :
    (∫ x, Real.exp (f₀ x + Real.log (μ.real Set.univ / ∫ y, Real.exp (f₀ y) ∂μ)) ∂μ) =
      μ.real Set.univ := by
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    simp at hμ
  have : NeZero μ := ⟨hμ0⟩
  have hI : 0 < ∫ y, Real.exp (f₀ y) ∂μ := integral_exp_pos hf
  have hc : Real.exp (Real.log (μ.real Set.univ / ∫ y, Real.exp (f₀ y) ∂μ)) =
      μ.real Set.univ / ∫ y, Real.exp (f₀ y) ∂μ := Real.exp_log (div_pos hμ hI)
  simp_rw [Real.exp_add]
  rw [integral_mul_const, hc]
  field_simp

/-! ## Determinant quotient and scaling -/

/-- **Determinant quotient in a diagonal frame.** If, in a frame where the matrix of `ω` is
the identity, the matrix of `ω_u` is diagonal with entries `l j`, then the quotient of the
two determinants is `∏ j, l j`. -/
theorem det_diagonal_div_det_one {n : ℕ} (l : Fin n → ℝ) :
    (Matrix.diagonal l).det / (1 : Matrix (Fin n) (Fin n) ℝ).det = ∏ j, l j := by
  rw [Matrix.det_diagonal, Matrix.det_one, div_one]

/-- **Change of frame.** For complex `n × n` matrices `P` (the frame change) and `H` (a
Hermitian matrix of a `(1,1)`-form), `det(Pᴴ H P) = |det P|² det H`, where
`|z|² = Complex.normSq z`. -/
theorem det_conjTranspose_mul_mul {n : ℕ} (P H : Matrix (Fin n) (Fin n) ℂ) :
    (P.conjTranspose * H * P).det = (Complex.normSq P.det : ℂ) * H.det := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose,
    Complex.normSq_eq_conj_mul_self, Complex.star_def]
  ring

/-- **The determinant quotient does not depend on the frame.** For an invertible frame change
`P` (`det P ≠ 0`), `det(Pᴴ H₁ P) / det(Pᴴ H₀ P) = det H₁ / det H₀`: both determinants pick up
the same factor `|det P|² ≠ 0`. No hypothesis on `H₀` is needed (division by zero is `0` on
both sides). -/
theorem det_ratio_change_of_frame {n : ℕ} (P H₀ H₁ : Matrix (Fin n) (Fin n) ℂ)
    (hP : P.det ≠ 0) :
    (P.conjTranspose * H₁ * P).det / (P.conjTranspose * H₀ * P).det = H₁.det / H₀.det := by
  rw [det_conjTranspose_mul_mul, det_conjTranspose_mul_mul]
  have h : (Complex.normSq P.det : ℂ) ≠ 0 := by
    exact_mod_cast (Complex.normSq_pos.mpr hP).ne'
  exact mul_div_mul_left _ _ h

/-- **Scaling a Hermitian matrix.** Multiplying a complex `n × n` matrix by a real constant
`a` multiplies its determinant by `aⁿ`. -/
theorem det_real_smul {n : ℕ} (a : ℝ) (G : Matrix (Fin n) (Fin n) ℂ) :
    (a • G).det = (a : ℂ) ^ n * G.det := by
  have h : a • G = (a : ℂ) • G := by
    ext i j
    simp [Complex.real_smul]
  rw [h, Matrix.det_smul, Fintype.card_fin]

/-- **Scaling adds a constant to the log determinant.** For `a > 0` and a real `n × n` matrix
`G` with `det G > 0`, `log det(a G) = n log a + log det G`. Since `n log a` is constant, the
Ricci form `−dd^c log det g` of `aω` equals that of `ω` (this consequence is not formalized
here). -/
theorem log_det_smul {n : ℕ} {a : ℝ} (ha : 0 < a) (G : Matrix (Fin n) (Fin n) ℝ)
    (hG : 0 < G.det) :
    Real.log ((a • G).det) = n * Real.log a + Real.log G.det := by
  rw [Matrix.det_smul, Fintype.card_fin, Real.log_mul (pow_ne_zero _ ha.ne') hG.ne',
    Real.log_pow]

/-! ## Products of Fubini–Study spheres -/

/-- **Einstein condition for `aω₁ + bω₂`.** The Ricci form of `aω₁ + bω₂` is `2ω₁ + 2ω₂`,
so `ρ = λω` means `λ a = 2` and `λ b = 2`. Such a real `λ` exists exactly when `a = b`.
Only `a ≠ 0` is used (the page has `a, b > 0`): any solution has `λ ≠ 0`, so `a = b`; and if
`a = b` then `λ = 2 / a` works. -/
theorem exists_einstein_const_iff {a b : ℝ} (ha : a ≠ 0) :
    (∃ l : ℝ, l * a = 2 ∧ l * b = 2) ↔ a = b := by
  constructor
  · rintro ⟨l, h1, h2⟩
    have hl : l ≠ 0 := by
      rintro rfl
      norm_num at h1
    exact mul_left_cancel₀ hl (h1.trans h2.symm)
  · rintro rfl
    exact ⟨2 / a, by field_simp, by field_simp⟩

/-! ## A curved metric in the class of the flat torus -/

/-- The density `A(x) = 1 − 2π²ε cos(2πx)` of the form `ω_u = A(x) dx ∧ dy` obtained from the
flat form `dx ∧ dy` on the square torus by adding `dd^c u` with `u = ε cos(2πx)`. -/
noncomputable def torusDensity (ε x : ℝ) : ℝ :=
  1 - 2 * Real.pi ^ 2 * ε * Real.cos (2 * Real.pi * x)

/-- The derivative of `y ↦ 2πy` is `2π`. -/
theorem hasDerivAt_two_pi_mul (x : ℝ) :
    HasDerivAt (fun y => 2 * Real.pi * y) (2 * Real.pi) x := by
  simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)

/-- **The density from the potential.** With the convention `dd^c u = ½ Δu dx ∧ dy` in one
complex variable, `A = 1 + ½ u''` for `u(y) = ε cos(2πy)`: here
`u'' = −4π²ε cos(2πx)`. -/
theorem torusDensity_eq_one_add_half_deriv_deriv (ε x : ℝ) :
    torusDensity ε x = 1 + 1 / 2 * deriv (deriv fun y => ε * Real.cos (2 * Real.pi * y)) x := by
  have hd : deriv (fun y => ε * Real.cos (2 * Real.pi * y)) =
      fun y => -(2 * Real.pi * ε) * Real.sin (2 * Real.pi * y) := by
    funext y
    rw [(((hasDerivAt_two_pi_mul y).cos).const_mul ε).deriv]
    ring
  rw [hd, (((hasDerivAt_two_pi_mul x).sin).const_mul (-(2 * Real.pi * ε))).deriv]
  unfold torusDensity
  ring

/-- **Positivity.** If `0 < 2π²ε < 1` then `A(x) > 0` for every `x`, since
`2π²ε cos(2πx) ≤ 2π²ε < 1` (the lower bound `0 < 2π²ε` is used to multiply `cos ≤ 1`). -/
theorem torusDensity_pos {ε : ℝ} (h0 : 0 < 2 * Real.pi ^ 2 * ε)
    (h1 : 2 * Real.pi ^ 2 * ε < 1) (x : ℝ) : 0 < torusDensity ε x := by
  unfold torusDensity
  have hc := mul_le_mul_of_nonneg_left (Real.cos_le_one (2 * Real.pi * x)) h0.le
  linarith

/-- **First derivative.** `A'(x) = 4π³ε sin(2πx)`. -/
theorem hasDerivAt_torusDensity (ε x : ℝ) :
    HasDerivAt (torusDensity ε) (4 * Real.pi ^ 3 * ε * Real.sin (2 * Real.pi * x)) x := by
  have h := (((hasDerivAt_two_pi_mul x).cos).const_mul (2 * Real.pi ^ 2 * ε)).const_sub 1
  have e : 4 * Real.pi ^ 3 * ε * Real.sin (2 * Real.pi * x) =
      -(2 * Real.pi ^ 2 * ε * (-Real.sin (2 * Real.pi * x) * (2 * Real.pi))) := by ring
  rw [e]
  exact h

/-- The derivative of `A` as a function: `A' = 4π³ε sin(2π ·)`. -/
theorem deriv_torusDensity (ε : ℝ) :
    deriv (torusDensity ε) = fun x => 4 * Real.pi ^ 3 * ε * Real.sin (2 * Real.pi * x) := by
  funext x
  exact (hasDerivAt_torusDensity ε x).deriv

/-- **Second derivative.** `A''(x) = 8π⁴ε cos(2πx)`. -/
theorem hasDerivAt_deriv_torusDensity (ε x : ℝ) :
    HasDerivAt (deriv (torusDensity ε)) (8 * Real.pi ^ 4 * ε * Real.cos (2 * Real.pi * x)) x := by
  rw [deriv_torusDensity]
  convert ((hasDerivAt_two_pi_mul x).sin).const_mul (4 * Real.pi ^ 3 * ε) using 1
  ring

/-- **Critical point at `0`.** `A'(0) = 0`. -/
theorem deriv_torusDensity_zero (ε : ℝ) : deriv (torusDensity ε) 0 = 0 := by
  rw [deriv_torusDensity]
  simp

/-- **The Ricci density at `0`.** If `0 < 2π²ε < 1` (so `A > 0` everywhere and `log A` is
smooth), then `(log A)''(0) = 8π⁴ε / A(0)`. This is `A''(0)/A(0) − (A'(0)/A(0))²` with
`A'(0) = 0`. -/
theorem deriv_deriv_log_torusDensity_zero {ε : ℝ} (h0 : 0 < 2 * Real.pi ^ 2 * ε)
    (h1 : 2 * Real.pi ^ 2 * ε < 1) :
    deriv (deriv fun x => Real.log (torusDensity ε x)) 0 =
      8 * Real.pi ^ 4 * ε / torusDensity ε 0 := by
  have hA := torusDensity_pos h0 h1
  have hd : deriv (fun x => Real.log (torusDensity ε x)) =
      fun x => 4 * Real.pi ^ 3 * ε * Real.sin (2 * Real.pi * x) / torusDensity ε x := by
    funext x
    exact ((hasDerivAt_torusDensity ε x).log (hA x).ne').deriv
  have hs := ((hasDerivAt_two_pi_mul 0).sin).const_mul (4 * Real.pi ^ 3 * ε)
  have hq : HasDerivAt
      (fun x => 4 * Real.pi ^ 3 * ε * Real.sin (2 * Real.pi * x) / torusDensity ε x) _ 0 :=
    hs.div (hasDerivAt_torusDensity ε 0) (hA 0).ne'
  rw [hd, hq.deriv, mul_zero, Real.sin_zero, Real.cos_zero,
    div_eq_div_iff (pow_ne_zero 2 (hA 0).ne') (hA 0).ne']
  ring

/-- **The curved metric is not flat.** If `0 < 2π²ε < 1` then `(log A)''(0) > 0`. Hence the
Ricci form `−dd^c log A` is nonzero at `x = 0` (this geometric reading is not formalized
here), although `A dx ∧ dy` lies in the class of the flat form `dx ∧ dy`. -/
theorem deriv_deriv_log_torusDensity_zero_pos {ε : ℝ} (h0 : 0 < 2 * Real.pi ^ 2 * ε)
    (h1 : 2 * Real.pi ^ 2 * ε < 1) :
    0 < deriv (deriv fun x => Real.log (torusDensity ε x)) 0 := by
  rw [deriv_deriv_log_torusDensity_zero h0 h1]
  have h8 : 8 * Real.pi ^ 4 * ε = 4 * Real.pi ^ 2 * (2 * Real.pi ^ 2 * ε) := by ring
  rw [h8]
  exact div_pos (mul_pos (by positivity) h0) (torusDensity_pos h0 h1 0)

/-! ## The trace step -/

/-- For positive `l j` with `∏ j, l j = 1`, the logarithms sum to zero. -/
theorem sum_log_eq_zero_of_prod_eq_one {n : ℕ} (l : Fin n → ℝ) (hpos : ∀ j, 0 < l j)
    (hprod : ∏ j, l j = 1) : (∑ j, Real.log (l j)) = 0 := by
  rw [← Real.log_prod (fun j _ => (hpos j).ne'), hprod, Real.log_one]

/-- **Trace step (AM–GM).** If the eigenvalues `l j > 0` of `ω_u` relative to `ω` have product
`1`, then their sum (the trace `tr_ω ω_u`) is at least `n`. The proof sums
`log l_j ≤ l_j − 1`. -/
theorem card_le_sum_of_prod_eq_one {n : ℕ} (l : Fin n → ℝ) (hpos : ∀ j, 0 < l j)
    (hprod : ∏ j, l j = 1) : (n : ℝ) ≤ ∑ j, l j := by
  have h := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
    Real.log_le_sub_one_of_pos (hpos j)
  rw [sum_log_eq_zero_of_prod_eq_one l hpos hprod, Finset.sum_sub_distrib] at h
  have hn : (∑ _j : Fin n, (1 : ℝ)) = n := by simp
  linarith

/-- **Equality in the trace step.** Under the same hypotheses, `∑ j, l j = n` exactly when
every `l j = 1`. Each term `l_j − 1 − log l_j` is `≥ 0`, with equality only at `l_j = 1`
(`Real.log_lt_sub_one_of_pos`). -/
theorem sum_eq_card_iff_of_prod_eq_one {n : ℕ} (l : Fin n → ℝ) (hpos : ∀ j, 0 < l j)
    (hprod : ∏ j, l j = 1) : (∑ j, l j) = n ↔ ∀ j, l j = 1 := by
  constructor
  · intro hsum j
    have hnn : ∀ i ∈ Finset.univ, 0 ≤ l i - 1 - Real.log (l i) := fun i _ => by
      linarith [Real.log_le_sub_one_of_pos (hpos i)]
    have hz : (∑ i, (l i - 1 - Real.log (l i))) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        sum_log_eq_zero_of_prod_eq_one l hpos hprod, hsum]
      simp
    have hj := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hz j (Finset.mem_univ j)
    by_contra hne
    have := Real.log_lt_sub_one_of_pos (hpos j) hne
    linarith
  · intro h
    simp [h]

/-! ## Uniqueness for a negative Einstein constant -/

/-- **Eigenvalues at most one.** If `0 < m j ≤ 1` for all `j` (the eigenvalues of `ω_u`
relative to `ω_v` at a maximum of `u − v`), then `log ∏ j, m j ≤ 0`. -/
theorem log_prod_nonpos_of_le_one {n : ℕ} (m : Fin n → ℝ) (hpos : ∀ j, 0 < m j)
    (hle : ∀ j, m j ≤ 1) : Real.log (∏ j, m j) ≤ 0 :=
  Real.log_nonpos (Finset.prod_nonneg fun j _ => (hpos j).le)
    (Finset.prod_le_one₀ (fun j _ => (hpos j).le) fun j _ => hle j)

/-- **Maximum-point inequality for `Λ < 0`.** At a maximum point of `w = u − v`, the
difference of the two scalar equations reads `−Λ w = log ∏ j, m j` with `0 < m j ≤ 1`. If
`Λ < 0` then `w ≤ 0`, so `max (u − v) ≤ 0`; exchanging `u, v` gives `u = v` (that last step
is not formalized here). The sign `Λ < 0` is used to divide by `−Λ > 0`. -/
theorem nonpos_of_neg_mul_eq_log_prod {n : ℕ} (m : Fin n → ℝ) (hpos : ∀ j, 0 < m j)
    (hle : ∀ j, m j ≤ 1) {Λ w : ℝ} (hΛ : Λ < 0) (h : -Λ * w = Real.log (∏ j, m j)) :
    w ≤ 0 := by
  have h1 := log_prod_nonpos_of_le_one m hpos hle
  rw [← h] at h1
  by_contra hw
  have := mul_pos (neg_pos.mpr hΛ) (not_le.mp hw)
  linarith

end RicciFlow.Complex.CalabiVolumeNormalization
