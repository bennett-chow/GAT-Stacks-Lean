/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # The first derivative estimate in a holomorphic chart: scalar steps

Source: *A first derivative estimate in a holomorphic chart*,
`foundations/kahler-ricci-flow/connection-estimate.html` (sections `#cigar-connection`,
`#cutoff`, `#cutoff-proof`, `#compare-squares`, `#norm`). That page bounds the connection
difference `Ψ = ∇_g − ∇_flat` of a Kähler–Ricci flow in a fixed holomorphic chart. Write
`P = |Ψ|²_g`, `Y` for the squared norm of all first covariant derivatives of `Ψ`, and
`L = ∂_t − Δ_g` with the real Laplacian. The page proves `LP = −2Y`, localizes with a cutoff
`η`, and removes the cutoff error with the trace `H = tr_h g`.

This file proves the decisive scalar and finite-dimensional steps. It does **not** formalize
tensors on a manifold, the identity `LP = −2Y`, the maximum principle or the final bound
`P ≤ C`; these are not proved here.

* **Cigar check.** With `a = e^{4t}`, `s = |z|²`, `D = a + s`, the cigar has
  `P = 2s/D`. We prove `∂_t P = −8as/D²` (`cigarP_hasDerivAt_time`), the two radial
  derivatives `∂_s P = 2a/D²` and `∂_s(2a/D²) = −4a/D³`, the radial Laplacian
  `4D(∂_sP + s∂_s²P) = 8a(a − s)/D²` (`cigar_radial_laplacian`), and
  `∂_tP − Δ_gP = −2 · (4a²/D²)` (`cigar_heat_operator`), i.e. `LP = −2Y` with
  `Y = 4a²/D²`. At the tip `s = 0`: `∂_tP = 0`, `Δ_gP = 8`, `LP = −8` (`cigar_tip`). The
  connection coefficient algebra (`∂_z̄Γ = −a/D²`, `G⁻¹|Γ|² = 2s/D`, `G⁻²(a/D²)² = 4a²/D²`,
  `∂_zΓ − Γ² = 0`) is checked as identities of rational expressions; the Wirtinger
  derivatives themselves are not formalized here.
* **Cutoff.** For `a < d` and `q = expNegInvGlue` (`q(x) = e^{−1/x}` for `x > 0`, zero
  otherwise), `η(s) = q(d − s)/(q(d − s) + q(s − a))` has positive denominator, equals one
  for `s ≤ a`, zero for `s ≥ d`, lies in `[0, 1]` and is `C^n` for every `n : ℕ∞`.
* **Young and localization.** `8η|dη|√(PY) ≤ η²Y + 16|dη|²P` (`young_cross`), and the
  localized inequality `−2η²Y − PΔ_g(η²) − 4η⟨dη, dP⟩ ≤ −η²Y + (K + 16|dη|²)P`
  (`localized_bound`) as an inequality of real numbers, given `|⟨dη, dP⟩| ≤ |dη| · 2√(PY)`
  and `−Δ_g(η²) ≤ K`. The pointwise bound `|2 Re⟨v, ψ⟩| ≤ 2|v||ψ|` is `abs_two_re_inner_le`.
* **Trace comparison.** For eigenvalues `λ_i ≥ c > 0` and nonnegative numerators,
  `c P ≤ Q` (`trace_comparison`); the index-raising identity (`raised_index`); with
  `A = (C₁ + 1)/(2c)`, `C₁P − 2AcP = −P` (`choice_of_A`) and the barrier inequality
  `Lloc + A · LH ≤ −W − P` from `Lloc ≤ −W + C₁P` and `LH ≤ −2cP` (`barrier_bound`).
* **Real and complex squares.** `½|A − iB|² + ½|A + iB|² = |A|² + |B|²` in any complex
  inner product space (`half_norm_sq_sub_add_I_smul`).
-/

namespace RicciFlow.Analysis.Kahler.ConnectionEstimateCutoff

/-! ### The cigar check -/

/-- Time derivative of the cigar quantity `P = 2s/(a + s)` with `a = e^{4t}` at a fixed
point with `s = |z|² ≥ 0`: `∂_t P = −8as/(a + s)²`. The hypothesis `0 ≤ s` keeps the
denominator `e^{4t} + s` positive. -/
theorem cigarP_hasDerivAt_time (s t : ℝ) (hs : 0 ≤ s) :
    HasDerivAt (fun t : ℝ => 2 * s / (Real.exp (4 * t) + s))
      (-8 * Real.exp (4 * t) * s / (Real.exp (4 * t) + s) ^ 2) t := by
  have hD : HasDerivAt (fun t : ℝ => Real.exp (4 * t) + s) (Real.exp (4 * t) * (4 * 1)) t :=
    (((hasDerivAt_id' t).const_mul 4).exp).add_const s
  have hne : Real.exp (4 * t) + s ≠ 0 := (add_pos_of_pos_of_nonneg (Real.exp_pos _) hs).ne'
  convert (hasDerivAt_const t (2 * s)).fun_div hD hne using 1
  ring

/-- Radial derivative of the cigar quantity at fixed time: for `a > 0` and `s ≥ 0`,
`∂_s (2s/(a + s)) = 2a/(a + s)²`. The hypotheses keep `a + s > 0`. -/
theorem cigarP_hasDerivAt_radial {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) :
    HasDerivAt (fun s : ℝ => 2 * s / (a + s)) (2 * a / (a + s) ^ 2) s := by
  have hne : a + s ≠ 0 := (add_pos_of_pos_of_nonneg ha hs).ne'
  convert ((hasDerivAt_id' s).const_mul 2).fun_div ((hasDerivAt_id' s).const_add a) hne
    using 1
  ring

/-- Second radial derivative of the cigar quantity: for `a > 0` and `s ≥ 0`,
`∂_s (2a/(a + s)²) = −4a/(a + s)³`. -/
theorem cigarP_hasDerivAt_radial_two {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) :
    HasDerivAt (fun s : ℝ => 2 * a / (a + s) ^ 2) (-4 * a / (a + s) ^ 3) s := by
  have hne : a + s ≠ 0 := (add_pos_of_pos_of_nonneg ha hs).ne'
  convert (hasDerivAt_const s (2 * a)).fun_div
    (((hasDerivAt_id' s).const_add a).fun_pow 2) (pow_ne_zero 2 hne) using 1
  field_simp
  ring

/-- The radial form of the Laplacian on the cigar. For a radial function `f(s)` with
`s = z z̄`, `∂_z̄ ∂_z f = f′ + s f″`, and `Δ_g = 4D ∂_z̄ ∂_z` since `g_{zz̄} = 1/(2D)`.
With `f′ = 2a/D²` and `f″ = −4a/D³` this gives `Δ_g P = 8a(a − s)/D²` whenever
`D = a + s ≠ 0`. Only this algebraic identity is proved here. -/
theorem cigar_radial_laplacian {a s : ℝ} (hD : a + s ≠ 0) :
    4 * (a + s) * (2 * a / (a + s) ^ 2 + s * (-4 * a / (a + s) ^ 3)) =
      8 * a * (a - s) / (a + s) ^ 2 := by
  field_simp
  ring

/-- The heat operator on the cigar: `∂_tP − Δ_gP = −8as/D² − 8a(a − s)/D² = −2 · (4a²/D²)`,
that is `LP = −2Y` with `Y = 4a²/D²`. This identity holds for all real `a, s`. -/
theorem cigar_heat_operator (a s : ℝ) :
    -8 * a * s / (a + s) ^ 2 - 8 * a * (a - s) / (a + s) ^ 2 =
      -2 * (4 * a ^ 2 / (a + s) ^ 2) := by
  ring

/-- At the tip `s = 0` of the cigar (with `a = e^{4t} ≠ 0`): the time derivative
`−8as/D²` vanishes, the Laplacian `8a(a − s)/D²` equals `8`, and `LP = −8`. -/
theorem cigar_tip {a : ℝ} (ha : a ≠ 0) :
    -8 * a * 0 / (a + 0) ^ 2 = 0 ∧ 8 * a * (a - 0) / (a + 0) ^ 2 = 8 ∧
      -8 * a * 0 / (a + 0) ^ 2 - 8 * a * (a - 0) / (a + 0) ^ 2 = -8 := by
  have h2 : (a + 0) ^ 2 ≠ 0 := by simpa using pow_ne_zero 2 ha
  refine ⟨by simp, ?_, ?_⟩
  · rw [div_eq_iff h2]
    ring
  · rw [← sub_div, div_eq_iff h2]
    ring

/-- Connection coefficient algebra on the cigar, with `D = a + s ≠ 0`, `s = z z̄`,
`G = g_{zz̄} = 1/(2D)` and `Γ = −z̄/D`:
`∂_z̄Γ = −1/D + z z̄/D² = −a/D²`; `P = G⁻¹|Γ|² = 2D · s/D² = 2s/D`; and
`Y = G⁻² (a/D²)² = 4a²/D²`. Only these rational identities are proved here. -/
theorem cigar_connection_algebra {a s : ℝ} (hD : a + s ≠ 0) :
    -1 / (a + s) + s / (a + s) ^ 2 = -a / (a + s) ^ 2 ∧
      2 * (a + s) * (s / (a + s) ^ 2) = 2 * s / (a + s) ∧
      (2 * (a + s)) ^ 2 * (a / (a + s) ^ 2) ^ 2 = 4 * a ^ 2 / (a + s) ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    ring
  · field_simp
  · field_simp
    ring

/-- The holomorphic derivative component vanishes on the cigar: with `Γ = −z̄/D`,
`∂_zΓ = z̄²/D²`, so `∂_zΓ − Γ² = z̄²/D² − (−z̄/D)² = 0`. Only the last identity (for any
complex `z̄`, `D`) is proved here. -/
theorem cigar_dz_gamma (zbar D : ℂ) : zbar ^ 2 / D ^ 2 - (-zbar / D) ^ 2 = 0 := by
  ring

/-! ### The cutoff -/

/-- The page's cutoff `η(s) = q(d − s)/(q(d − s) + q(s − a))`, where `q = expNegInvGlue`
is `q(x) = e^{−1/x}` for `x > 0` and `0` otherwise. Here `s = |z|²`, `a` is the square of
the middle radius and `d` lies strictly between `a` and the square of the outer radius. -/
noncomputable def cutoff (a d s : ℝ) : ℝ :=
  expNegInvGlue (d - s) / (expNegInvGlue (d - s) + expNegInvGlue (s - a))

/-- For `a < d` the denominator of the cutoff is positive at every `s`: if `s < d` the
first term is positive, and otherwise `s ≥ d > a` makes the second term positive. -/
theorem cutoff_denom_pos {a d : ℝ} (had : a < d) (s : ℝ) :
    0 < expNegInvGlue (d - s) + expNegInvGlue (s - a) := by
  by_cases h : s < d
  · exact add_pos_of_pos_of_nonneg (expNegInvGlue.pos_of_pos (sub_pos.2 h))
      (expNegInvGlue.nonneg _)
  · have hds : d ≤ s := not_lt.mp h
    exact add_pos_of_nonneg_of_pos (expNegInvGlue.nonneg _)
      (expNegInvGlue.pos_of_pos (by linarith))

/-- The cutoff equals one on the middle ball: for `a < d` and `s ≤ a`, `q(s − a) = 0` and
`q(d − s) > 0`, so `η(s) = 1`. -/
theorem cutoff_eq_one {a d s : ℝ} (had : a < d) (hs : s ≤ a) : cutoff a d s = 1 := by
  unfold cutoff
  rw [expNegInvGlue.zero_of_nonpos (sub_nonpos.2 hs), add_zero,
    div_self (expNegInvGlue.pos_of_pos (by linarith)).ne']

/-- The cutoff vanishes for `s ≥ d`, since its numerator `q(d − s)` vanishes there. -/
theorem cutoff_eq_zero {a d s : ℝ} (hs : d ≤ s) : cutoff a d s = 0 := by
  unfold cutoff
  rw [expNegInvGlue.zero_of_nonpos (sub_nonpos.2 hs), zero_div]

/-- The cutoff takes values in `[0, 1]`: numerator and second summand are nonnegative.
(No hypothesis on `a, d` is needed; with Lean's convention `x/0 = 0`.) -/
theorem cutoff_mem_Icc (a d s : ℝ) : cutoff a d s ∈ Set.Icc (0 : ℝ) 1 := by
  have h0 := expNegInvGlue.nonneg (d - s)
  have h1 := expNegInvGlue.nonneg (s - a)
  exact ⟨div_nonneg h0 (add_nonneg h0 h1),
    div_le_one_of_le₀ (le_add_of_nonneg_right h1) (add_nonneg h0 h1)⟩

/-- For `a < d` the cutoff is `C^n` in `s` for every `n : ℕ∞` (in particular smooth): it is
a quotient of smooth functions (`expNegInvGlue.contDiff`) with denominator positive by
`cutoff_denom_pos`. -/
theorem cutoff_contDiff {a d : ℝ} (had : a < d) (n : ℕ∞) : ContDiff ℝ n (cutoff a d) := by
  have h1 : ContDiff ℝ n (fun s : ℝ => expNegInvGlue (d - s)) :=
    expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)
  have h2 : ContDiff ℝ n (fun s : ℝ => expNegInvGlue (s - a)) :=
    expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)
  exact h1.div (h1.add h2) fun s => (cutoff_denom_pos had s).ne'

/-! ### Young's inequality and the localized estimate -/

/-- The Young step for the cross term: for `P, Y ≥ 0` and any reals `η`, `e`
(on the page `e = |dη|_g`), `8ηe√(PY) ≤ η²Y + 16e²P`. This is the nonnegativity of
`(η√Y − 4e√P)²`; `P ≥ 0` and `Y ≥ 0` are used for `√(PY) = √P√Y` and `(√P)² = P`,
`(√Y)² = Y`. -/
theorem young_cross {P Y : ℝ} (hP : 0 ≤ P) (hY : 0 ≤ Y) (η e : ℝ) :
    8 * η * e * Real.sqrt (P * Y) ≤ η ^ 2 * Y + 16 * e ^ 2 * P := by
  have hY' : η ^ 2 * Y = (η * Real.sqrt Y) ^ 2 := by rw [mul_pow, Real.sq_sqrt hY]
  have hP' : 16 * e ^ 2 * P = (4 * e * Real.sqrt P) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hP]
    ring
  rw [Real.sqrt_mul hP, hY', hP']
  nlinarith [sq_nonneg (η * Real.sqrt Y - 4 * e * Real.sqrt P)]

/-- The localized inequality as a statement about real numbers. On the page
`L(η²P) = −2η²Y − PΔ_g(η²) − 4η⟨dη, dP⟩_g`; here `Lap` stands for `Δ_g(η²)`, `G` for
`⟨dη, dP⟩_g` and `e` for `|dη|_g`. Assume `η ≥ 0`, `P, Y ≥ 0`, the gradient bound
`|G| ≤ e · 2√(PY)` (from `|dP|_g ≤ 2√(PY)`) and `−Lap ≤ K`. Then
`−2η²Y − P·Lap − 4ηG ≤ −η²Y + (K + 16e²)P`, the page's `L(η²P) ≤ −η²Y + C₁P` with
`C₁ = K + 16 sup|dη|²_g`. `P ≥ 0` bounds `−P·Lap ≤ KP`; `η ≥ 0` and the gradient bound give
`−4ηG ≤ 8ηe√(PY)`, which `young_cross` bounds. -/
theorem localized_bound {η e P Y Lap G K : ℝ} (hη : 0 ≤ η) (hP : 0 ≤ P) (hY : 0 ≤ Y)
    (hG : |G| ≤ e * (2 * Real.sqrt (P * Y))) (hLap : -Lap ≤ K) :
    -2 * η ^ 2 * Y - P * Lap - 4 * η * G ≤ -η ^ 2 * Y + (K + 16 * e ^ 2) * P := by
  have hy := young_cross hP hY η e
  have h1 : 4 * η * -G ≤ 4 * η * (e * (2 * Real.sqrt (P * Y))) :=
    mul_le_mul_of_nonneg_left ((neg_le_abs G).trans hG) (by linarith)
  have h2 : P * -Lap ≤ P * K := mul_le_mul_of_nonneg_left hLap hP
  nlinarith

/-- The pointwise derivative of a squared norm: for vectors `v` (on the page `∇_eΨ`) and
`ψ` (on the page `Ψ`) in a complex inner product space, `|2 Re⟨v, ψ⟩| ≤ 2‖v‖‖ψ‖`. With
`e P = 2 Re⟨∇_eΨ, Ψ⟩` this is `|eP| ≤ 2|∇_eΨ|√P`; that identity for `eP` is not proved
here. -/
theorem abs_two_re_inner_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v ψ : E) : |2 * (inner ℂ v ψ).re| ≤ 2 * ‖v‖ * ‖ψ‖ := by
  rw [abs_mul, abs_two, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm v ψ)) zero_le_two

/-! ### The trace comparison and the choice of `A` -/

/-- The trace comparison `Q ≥ cP` in an `h`-unitary frame diagonalizing `g`. With
eigenvalues `λ_i ≥ c > 0` and numerators `x i p q = |∂_i g_{pq̄}|² ≥ 0`,
`P = ∑ x/(λ_iλ_pλ_q)` and `Q = ∑ x/(λ_pλ_q)` satisfy `c P ≤ Q`: each term of `Q` is
`λ_i ≥ c` times the corresponding term of `P`. -/
theorem trace_comparison {ι : Type*} [Fintype ι] (lam : ι → ℝ) {c : ℝ} (hc : 0 < c)
    (hlam : ∀ i, c ≤ lam i) (x : ι → ι → ι → ℝ) (hx : ∀ i p q, 0 ≤ x i p q) :
    c * (∑ i, ∑ p, ∑ q, x i p q / (lam i * lam p * lam q)) ≤
      ∑ i, ∑ p, ∑ q, x i p q / (lam p * lam q) := by
  simp_rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun p _ =>
    Finset.sum_le_sum fun q _ => ?_
  have hi : 0 < lam i := hc.trans_le (hlam i)
  have hp : 0 < lam p := hc.trans_le (hlam p)
  have hq : 0 < lam q := hc.trans_le (hlam q)
  rw [← mul_div_assoc, div_le_div_iff₀ (mul_pos (mul_pos hi hp) hq) (mul_pos hp hq)]
  have := mul_nonneg (mul_nonneg (hx i p q) (mul_pos hp hq).le) (sub_nonneg.2 (hlam i))
  nlinarith

/-- Raising the output index: with `Ψ^q_{ip} = λ_q⁻¹ ∂_i g_{pq̄}` (here `x = ∂_i g_{pq̄}`,
written as a real number standing for its modulus), the contribution
`(λ_q/(λ_iλ_p)) |Ψ^q_{ip}|²` to `P` equals `|∂_i g_{pq̄}|²/(λ_iλ_pλ_q)`. Only `λ_q ≠ 0` is
needed. -/
theorem raised_index {li lp lq : ℝ} (hq : lq ≠ 0) (x : ℝ) :
    lq / (li * lp) * (x / lq) ^ 2 = x ^ 2 / (li * lp * lq) := by
  rw [div_pow, div_mul_div_comm, show lq * x ^ 2 = x ^ 2 * lq by ring,
    show li * lp * lq ^ 2 = li * lp * lq * lq by ring, mul_div_mul_right _ _ hq]

/-- The choice `A = (C₁ + 1)/(2c)` turns the error into `−P`: `C₁P − 2AcP = −P` for
`c ≠ 0`. -/
theorem choice_of_A (C₁ P : ℝ) {c : ℝ} (hc : c ≠ 0) :
    C₁ * P - 2 * ((C₁ + 1) / (2 * c)) * c * P = -P := by
  field_simp
  ring

/-- The barrier inequality `L(η²P + AH) ≤ −η²Y − P` as an inequality of real numbers.
Here `Lloc` stands for `L(η²P)`, `LH` for `L H`, and `W` for `η²Y`. From
`Lloc ≤ −W + C₁P` and `LH ≤ −2cP`, with `c > 0`, `C₁ ≥ 0` (so `A = (C₁ + 1)/(2c) ≥ 0`),
`Lloc + A · LH ≤ −W − P`. -/
theorem barrier_bound {Lloc LH W C₁ P c : ℝ} (hc : 0 < c) (hC : 0 ≤ C₁)
    (hloc : Lloc ≤ -W + C₁ * P) (hH : LH ≤ -2 * c * P) :
    Lloc + (C₁ + 1) / (2 * c) * LH ≤ -W - P := by
  have hA : 0 ≤ (C₁ + 1) / (2 * c) := div_nonneg (by linarith) (by linarith)
  have h1 := mul_le_mul_of_nonneg_left hH hA
  have h2 : (C₁ + 1) / (2 * c) * (-2 * c * P) = -((C₁ + 1) * P) := by
    field_simp
  linarith

/-! ### Real and complex squares -/

/-- For a real orthonormal pair `e, Je`, take the unitary frame `Z = (e − iJe)/√2`, and put
`A = ∇_eΨ`, `B = ∇_{Je}Ψ`. The page writes `|∇_ZΨ|² + |∇_Z̄Ψ|² = ½|A − iB|² + ½|A + iB|²`.
(With `Z = r(e − iJe)` the coefficient is `r²` in place of `½`; `r = 1/2` would lose half the
real sum.) We prove the second equality,
`½‖A − iB‖² + ½‖A + iB‖² = ‖A‖² + ‖B‖²`, in any complex inner product space, from the
parallelogram law and `‖i B‖ = ‖B‖`. -/
theorem half_norm_sq_sub_add_I_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (A B : E) :
    1 / 2 * ‖A - Complex.I • B‖ ^ 2 + 1 / 2 * ‖A + Complex.I • B‖ ^ 2 =
      ‖A‖ ^ 2 + ‖B‖ ^ 2 := by
  have h := parallelogram_law_with_norm ℂ A (Complex.I • B)
  rw [norm_smul, Complex.norm_I, one_mul] at h
  linarith

end RicciFlow.Analysis.Kahler.ConnectionEstimateCutoff
