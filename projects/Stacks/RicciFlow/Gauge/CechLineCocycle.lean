/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # The Čech cocycle of a Hermitian line: pointwise algebra

Source: Gauge Theory, Donaldson's diagonalization theorem, "From a line to a surface"
(`gauge-theory/donaldson/lines.html`, sections `#phases`, `#integers`, `#choices`, `#rows`,
`#comparison`, `#overlap-degree`, `#curvature`, `#frame-sign`, `#zero`).

On a finite good cover `(U_i)` of a manifold choose unit frames `e_i` of a Hermitian line and
real logarithms `f_ij` of the transitions, `e_j = e_i exp(2πi f_ij)`. The Čech coboundary is
the alternating sum obtained by deleting each index in turn, beginning with a plus:
`(δh)_ij = h_j - h_i`, `(δf)_ijk = f_jk - f_ik + f_ij`,
`(δn)_ijkl = n_jkl - n_ikl + n_ijl - n_ijk`.
The integer cocycle of the first Chern class is `n = δf`.

This file proves the decisive identities of that page **at one point**. A cochain is a
function of the indices with values in a real vector space `M` (the value of a function or
form at the point). A partition of unity is replaced by its values `ρ l` at the point, with
`∑ l, ρ l = 1`. Supports, smoothness, the restriction to overlaps and the convention "each
term is zero outside its chart" are not modelled here.

What is proved:
* `delta2_delta1`: `δ(δf) = 0`, so `n = δf` is a cocycle.
* `delta1_add_delta0`, `delta1_add_intCochain`: changing frames by `exp(2πi h_i)` does not
  change `δf`; changing lifts by an integer cochain `c` changes `δf` by the integer `δc`.
* `delta1_int_of_exp`: if the transitions satisfy `g_ij g_jk = g_ik` with `g = exp(2πi f)`,
  then `(δf)_ijk` is an integer.
* `homotopy_degree_one`, `homotopy_degree_two`: with `(Ha)_{i…} = ∑ l, ρ l a_{l i…}`, the
  homotopy formula `δH + Hδ = I` in overlap degrees one and two.
* `delta1_weightedSum`: for a cocycle `n`, `f_ij = ∑ l, ρ l n_lij` satisfies `δf = n`.
* `delta0_weightedSum`: for a cocycle `f`, `h_i = ∑ l, ρ l f_li` satisfies `h_j - h_i = f_ij`.
* `totalD_comp`, `totalD_line_primitive`: in the total complex with `D = δ + (-1)^p d` on
  bidegree `(p, q)`, `D ∘ D = 0`, and `D(f + b) = n - c` when `δf = n`, `δb = df`, `db = -c`.
* `hasDerivAt_exp_phase`, `inv_mul_deriv_exp_phase`: for `g = exp(2πi f)`,
  `g⁻¹ g' = 2πi f'` (the frame change `A_j - A_i = g⁻¹ dg = 2πi df` in one variable).
* `integral_winding`: `∫₀^{2π} u⁻¹ u' dθ = 2πi` for `u θ = exp(iθ)`.
* `transverse_zero_factor`, `curvature_normalization`: `i(-2πi)/(2π) = 1` and
  `F/(2πi) = -(iF/(2π))`, i.e. `db_i = -c_A` with `c_A = iF_A/(2π)`.

The geometric statements built from these identities (the classification of Hermitian lines,
the comparison of Čech and de Rham cohomology, and the zero set formula) are not proved here.
-/

namespace RicciFlow.Gauge.CechLineCocycle

open Complex

/-- Čech coboundary of a `0`-cochain `h`: `(δh)_ij = h_j - h_i`. -/
def delta0 {ι M : Type*} [AddCommGroup M] (h : ι → M) (i j : ι) : M := h j - h i

/-- Čech coboundary of a `1`-cochain `f`: `(δf)_ijk = f_jk - f_ik + f_ij`
(delete each index in turn, beginning with a plus). -/
def delta1 {ι M : Type*} [AddCommGroup M] (f : ι → ι → M) (i j k : ι) : M :=
  f j k - f i k + f i j

/-- Čech coboundary of a `2`-cochain `n`: `(δn)_ijkl = n_jkl - n_ikl + n_ijl - n_ijk`. -/
def delta2 {ι M : Type*} [AddCommGroup M] (n : ι → ι → ι → M) (i j k l : ι) : M :=
  n j k l - n i k l + n i j l - n i j k

/-- The total differential `D = δ + (-1)^p d` on an element of overlap degree `p`.
Here `δ` (the Čech coboundary) and `d` (the internal differential) are additive maps of one
abelian group `G` in which all bidegrees are placed side by side. -/
def totalD {G : Type*} [AddCommGroup G] (δ d : G →+ G) (p : ℕ) (y : G) : G :=
  δ y + (-1 : ℤ) ^ p • d y

/-- Deletions cancel in pairs: `δ(δf) = 0` for every `1`-cochain `f`. No hypothesis on `f`.
Hence the integer cochain `n = δf` of the line is a cocycle (`lines.html#integers`). -/
theorem delta2_delta1 {ι M : Type*} [AddCommGroup M] (f : ι → ι → M) (i j k l : ι) :
    delta2 (delta1 f) i j k l = 0 := by
  simp only [delta2, delta1]
  abel

/-- Changing the frames `e_i` to `e_i exp(2πi h_i)` adds `h_j - h_i` to the logarithm `f_ij`;
the cocycle `δf` is unchanged because `δ(δh) = 0` (`lines.html#choices`). -/
theorem delta1_add_delta0 {ι M : Type*} [AddCommGroup M] (f : ι → ι → M) (h : ι → M)
    (i j k : ι) : delta1 (fun i j => f i j + delta0 h i j) i j k = delta1 f i j k := by
  simp only [delta1, delta0]
  abel

/-- Changing the lifts of the logarithms by an integer-valued cochain `c` changes `δf` by
`δc`, which is integer-valued (`lines.html#choices`). Only `c` is assumed integral. -/
theorem delta1_add_intCochain {ι : Type*} (f c : ι → ι → ℝ) (hc : ∀ i j, ∃ m : ℤ, c i j = m)
    (i j k : ι) : ∃ m : ℤ, delta1 (fun i j => f i j + c i j) i j k - delta1 f i j k = m := by
  obtain ⟨a, ha⟩ := hc j k
  obtain ⟨b, hb⟩ := hc i k
  obtain ⟨e, he⟩ := hc i j
  refine ⟨a - b + e, ?_⟩
  simp only [delta1]
  push_cast
  rw [← ha, ← hb, ← he]
  ring

/-- Integrality of the cocycle (`lines.html#integers`). If the transitions
`g_ij = exp(2πi f_ij)` satisfy `g_ij g_jk = g_ik` (the frames `e_j = e_i g_ij` are consistent
on the triple overlap), then `(δf)_ijk = f_jk - f_ik + f_ij` is an integer. -/
theorem delta1_int_of_exp {ι : Type*} (f : ι → ι → ℝ) (i j k : ι)
    (h : exp (2 * Real.pi * I * f i j) * exp (2 * Real.pi * I * f j k) =
      exp (2 * Real.pi * I * f i k)) :
    ∃ m : ℤ, delta1 f i j k = m := by
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2 : (2 * Real.pi * I : ℂ) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hπ) I_ne_zero
  have h1 : exp (2 * Real.pi * I * ((delta1 f i j k : ℝ) : ℂ)) = 1 := by
    simp only [delta1]
    push_cast
    rw [show 2 * (Real.pi : ℂ) * I * ((f j k : ℂ) - f i k + f i j) =
        2 * Real.pi * I * f i j + 2 * Real.pi * I * f j k - 2 * Real.pi * I * f i k by ring,
      exp_sub, exp_add, h, div_self (exp_ne_zero _)]
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
  have h3 : ((delta1 f i j k : ℝ) : ℂ) = ((m : ℝ) : ℂ) := by
    push_cast
    exact mul_left_cancel₀ h2 (by rw [hm]; ring)
  exact ⟨m, by exact_mod_cast h3⟩

/-- The homotopy `δH + Hδ = I` in overlap degree one (`lines.html#rows`, `p = 1`).
For weights with `∑ l, ρ l = 1` and any `1`-cochain `a`, put `(Ha)_i = ∑ l, ρ l a_li` and
`(H(δa))_ij = ∑ l, ρ l (δa)_lij`. Then `(Ha)_j - (Ha)_i + (H(δa))_ij = a_ij`: the term of
`H(δa)` that deletes the inserted `l` gives `∑ l, ρ l a_ij = a_ij`, the others cancel `δ(Ha)`.
Antisymmetry of `a` is not needed. -/
theorem homotopy_degree_one {ι M : Type*} [Fintype ι] [AddCommGroup M] [Module ℝ M]
    (ρ : ι → ℝ) (a : ι → ι → M) (hρ : (∑ l, ρ l) = 1) (i j : ι) :
    delta0 (fun i => ∑ l, ρ l • a l i) i j + (∑ l, ρ l • delta1 a l i j) = a i j := by
  have key : ∀ l, ρ l • a l j - ρ l • a l i + ρ l • delta1 a l i j = ρ l • a i j := by
    intro l
    simp only [delta1, smul_add, smul_sub]
    abel
  simp only [delta0]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  simp only [key]
  rw [← Finset.sum_smul, hρ, one_smul]

/-- The homotopy `δH + Hδ = I` in overlap degree two (`lines.html#rows`, `p = 2`).
For weights with `∑ l, ρ l = 1` and any `2`-cochain `b`, put `(Hb)_ij = ∑ l, ρ l b_lij`.
Then `(δ(Hb))_ijk + ∑ l, ρ l (δb)_lijk = b_ijk`. Antisymmetry of `b` is not needed. -/
theorem homotopy_degree_two {ι M : Type*} [Fintype ι] [AddCommGroup M] [Module ℝ M]
    (ρ : ι → ℝ) (b : ι → ι → ι → M) (hρ : (∑ l, ρ l) = 1) (i j k : ι) :
    delta1 (fun i j => ∑ l, ρ l • b l i j) i j k + (∑ l, ρ l • delta2 b l i j k) = b i j k := by
  have key : ∀ l, ρ l • b l j k - ρ l • b l i k + ρ l • b l i j + ρ l • delta2 b l i j k =
      ρ l • b i j k := by
    intro l
    simp only [delta2, smul_add, smul_sub]
    abel
  simp only [delta1]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  simp only [key]
  rw [← Finset.sum_smul, hρ, one_smul]

/-- Construction of logarithms from a cocycle (`lines.html#choices`). If `n` is a
`2`-cocycle (`δn = 0`) and `∑ l, ρ l = 1`, then `f_ij = ∑ l, ρ l n_lij` satisfies
`(δf)_ijk = ∑ l, ρ l (n_ljk - n_lik + n_lij) = ∑ l, ρ l n_ijk = n_ijk`.
Both hypotheses are used: the cocycle condition rewrites each bracket as `n_ijk`, and the
weights sum to one in the last step. -/
theorem delta1_weightedSum {ι M : Type*} [Fintype ι] [AddCommGroup M] [Module ℝ M]
    (ρ : ι → ℝ) (n : ι → ι → ι → M) (hρ : (∑ l, ρ l) = 1)
    (hn : ∀ i j k l, delta2 n i j k l = 0) (i j k : ι) :
    delta1 (fun i j => ∑ l, ρ l • n l i j) i j k = n i j k := by
  have h := homotopy_degree_two ρ n hρ i j k
  simp only [hn, smul_zero, Finset.sum_const_zero, add_zero] at h
  exact h

/-- Trivialization of a line with zero class (`lines.html#choices`). If `δf = 0` and
`∑ l, ρ l = 1`, then `h_i = ∑ l, ρ l f_li` satisfies `h_j - h_i = f_ij`, so the frames
`e_i exp(-2πi h_i)` agree on overlaps. -/
theorem delta0_weightedSum {ι M : Type*} [Fintype ι] [AddCommGroup M] [Module ℝ M]
    (ρ : ι → ℝ) (f : ι → ι → M) (hρ : (∑ l, ρ l) = 1)
    (hf : ∀ i j k, delta1 f i j k = 0) (i j : ι) :
    delta0 (fun i => ∑ l, ρ l • f l i) i j = f i j := by
  have h := homotopy_degree_one ρ f hρ i j
  simp only [hf, smul_zero, Finset.sum_const_zero, add_zero] at h
  exact h

/-- The sign in the total complex (`lines.html#comparison`). For `x` of bidegree `(p, q)`,
`Dx = δx + (-1)^p dx` has the component `δx` of bidegree `(p + 1, q)` and the component
`(-1)^p dx` of bidegree `(p, q + 1)`. Applying `D` with the sign of each bidegree gives
`D(Dx) = δδx + (-1)^(p+1) dδx + (-1)^p δdx + ddx = 0`, using `δδx = 0`, `ddx = 0` and
`δdx = dδx` at `x`. -/
theorem totalD_comp {G : Type*} [AddCommGroup G] (δ d : G →+ G) (p : ℕ) (x : G)
    (hδ : δ (δ x) = 0) (hd : d (d x) = 0) (hc : δ (d x) = d (δ x)) :
    totalD δ d (p + 1) (δ x) + totalD δ d p ((-1 : ℤ) ^ p • d x) = 0 := by
  simp only [totalD, map_zsmul, hδ, hd, hc, smul_zero, zero_add, add_zero]
  rw [← add_smul, pow_succ, mul_neg_one, neg_add_cancel, zero_smul]

/-- The line in the total complex (`lines.html#overlap-degree`, `#curvature`). Let `f` have
bidegree `(1, 0)` (the logarithms) and `b` bidegree `(0, 1)` (the real connection forms
`b_i = A_i/(2πi)`). If `δf = n`, `δb = df` (that is, `b_j - b_i = df_ij`) and `db = -c`
(with `c = c_A = iF_A/(2π)`), then `D(f + b) = δf - df + δb + db = n - c`. -/
theorem totalD_line_primitive {G : Type*} [AddCommGroup G] (δ d : G →+ G) (f b n c : G)
    (hf : δ f = n) (hb : δ b = d f) (hdb : d b = -c) :
    totalD δ d 1 f + totalD δ d 0 b = n - c := by
  simp only [totalD, pow_one, pow_zero, one_smul, neg_one_smul, hf, hb, hdb]
  abel

/-- Derivative of a transition `g = exp(2πi f)` (`lines.html#frame-sign`), in one real
variable: `g' = g · 2πi f'`. -/
theorem hasDerivAt_exp_phase (f : ℝ → ℝ) (f' x : ℝ) (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y => exp (2 * Real.pi * I * f y))
      (exp (2 * Real.pi * I * f x) * (2 * Real.pi * I * f')) x :=
  (hf.ofReal_comp.const_mul (2 * Real.pi * I)).cexp

/-- The frame-change formula `g⁻¹ g' = 2πi f'` for `g = exp(2πi f)` (`lines.html#frame-sign`):
`A_j - A_i = g_ij⁻¹ dg_ij = 2πi df_ij`, in one real variable. -/
theorem inv_mul_deriv_exp_phase (f : ℝ → ℝ) (f' x : ℝ) (hf : HasDerivAt f f' x) :
    (exp (2 * Real.pi * I * f x))⁻¹ * deriv (fun y => exp (2 * Real.pi * I * f y)) x =
      2 * Real.pi * I * f' := by
  rw [(hasDerivAt_exp_phase f f' x hf).deriv, ← mul_assoc, inv_mul_cancel₀ (exp_ne_zero _),
    one_mul]

/-- The positive circle integral of `u⁻¹ du` for the unit phase `u θ = exp(iθ)` of winding one
is `2πi` (`lines.html#zero`, `#tube`). -/
theorem integral_winding :
    (∫ θ in (0 : ℝ)..2 * Real.pi, (exp (I * θ))⁻¹ * deriv (fun t : ℝ => exp (I * t)) θ) =
      2 * Real.pi * I := by
  have h : ∀ θ : ℝ, (exp (I * θ))⁻¹ * deriv (fun t : ℝ => exp (I * t)) θ = I := by
    intro θ
    have hd : HasDerivAt (fun t : ℝ => exp (I * t)) (exp (I * θ) * (I * 1)) θ :=
      ((hasDerivAt_id (θ : ℂ)).const_mul I).cexp.comp_ofReal
    rw [hd.deriv, mul_one, ← mul_assoc, inv_mul_cancel₀ (exp_ne_zero _), one_mul]
  simp only [h, intervalIntegral.integral_const, sub_zero, Complex.real_smul]
  push_cast
  ring

/-- The normalization of a transverse zero (`lines.html#zero`): the boundary of the complement
of the tube runs the positive normal circle backwards, so the angular integral is `-2πi`, and
`(i/(2π)) · (-2πi) = 1`. -/
theorem transverse_zero_factor : I * (-(2 * Real.pi * I)) / (2 * Real.pi) = 1 := by
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [div_eq_one_iff_eq (mul_ne_zero two_ne_zero hπ)]
  linear_combination (-2 * (Real.pi : ℂ)) * I_sq

/-- The curvature normalization (`lines.html#curvature`): `F/(2πi) = -(iF/(2π))`, so the real
forms `b_i = A_i/(2πi)` satisfy `db_i = F_A/(2πi) = -c_A` with `c_A = iF_A/(2π)`. -/
theorem curvature_normalization (F : ℂ) : F / (2 * Real.pi * I) = -(I * F / (2 * Real.pi)) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2 : (2 * Real.pi : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hπ
  rw [div_eq_iff (mul_ne_zero h2 I_ne_zero),
    show -(I * F / (2 * Real.pi)) * (2 * Real.pi * I) =
      -(I * I) * F * ((2 * Real.pi) / (2 * Real.pi)) by ring,
    div_self h2, I_mul_I]
  ring

end RicciFlow.Gauge.CechLineCocycle
