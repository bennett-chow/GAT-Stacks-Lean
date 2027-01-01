/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Wronskian and endpoint pairing for the Jacobi equation in a parallel frame

Along a geodesic `γ` with velocity `T`, put `C(t)U = R(U,T)T`. In a parallel orthonormal frame a
Jacobi field becomes a curve `J : [a,b] → E` in a fixed real inner product space `E` solving the
linear system `J'' = -C(t) J`. Pair interchange and the two skew symmetries of the curvature tensor
make every `C(t)` symmetric: `⟨C(t)x, y⟩ = ⟨x, C(t)y⟩`.

For fields `V, W` with derivatives `V', W'` the index form on `[a,b]` is
`I(V,W) = ∫_a^b (⟨V', W'⟩ - ⟨C V, W⟩) dt`, so `I(W,W) = ∫ (|W'|² - ⟨C W, W⟩)`, the sign
convention of the lesson *The index lemma and conjugate points*. This file proves three identities.

* **Wronskian.** For two solutions `J, L` the quantity `⟨J', L⟩ - ⟨J, L'⟩` is constant
  (`wronskian_eq_left`). Its derivative is `-⟨C J, L⟩ + ⟨J, C L⟩ = 0` by symmetry of `C`.
* **Endpoint pairing.** For a solution `J` and a `C¹` field `W`,
  `I(J,W) = ⟨J'(b), W(b)⟩ - ⟨J'(a), W(a)⟩` (`indexForm_jacobi_eq`). The integrand is the
  derivative of `⟨J', W⟩`; no symmetry is used.
* **Splitting off the Jacobi field.** If `W - J` vanishes at both ends then
  `I(W,W) = I(J,J) + I(W-J, W-J)` (`indexForm_eq_jacobi_add`). The two mixed terms agree by
  symmetry of `C` and each equals `I(J, W-J)`, which is zero by the endpoint pairing.

Source: Riemannian Geometry, Foundations, lessons *Jacobi fields* (Wronskian of two Jacobi fields)
and *The index lemma and conjugate points*, ricciflow.org/threetheorems/riemannian-geometry/
foundations/jacobi/ and .../foundations/index-form/. Compare Hicks, *Notes on Differential
Geometry*, §10.1–10.2.

Derivatives are explicit data: `J'` is a function and the hypotheses say that `J` has derivative
`J' t` within `[a,b]` at every `t ∈ [a,b]` (one-sided at the ends).
-/

namespace RicciFlow.Geometry.Comparison.WronskianPairing

open Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Wronskian `W(J,L)(t) = ⟨J'(t), L(t)⟩ - ⟨J(t), L'(t)⟩` of two curves `J, L` in `E` with
chosen derivative curves `J', L'`. The order of the two terms follows the lesson on Jacobi fields:
the derivative of the first curve is paired with the second curve first. -/
def wronskian (J J' L L' : ℝ → E) (t : ℝ) : ℝ :=
  ⟪J' t, L t⟫ - ⟪J t, L' t⟫

/-- The index form `I(V,W) = ∫_a^b (⟨V'(t), W'(t)⟩ - ⟨C(t) V(t), W(t)⟩) dt` on `[a,b]`, for
curves `V, W` in `E` with chosen derivative curves `V', W'`. Here `C(t)` plays the role of the
curvature operator `U ↦ R(U,T)T` in a parallel frame. The curvature term carries a minus sign, so
`I(W,W) = ∫ (|W'|² - ⟨C W, W⟩)`; positive curvature lowers the index form. -/
noncomputable def indexForm (C : ℝ → E →L[ℝ] E) (a b : ℝ) (V V' W W' : ℝ → E) : ℝ :=
  ∫ t in a..b, (⟪V' t, W' t⟫ - ⟪C t (V t), W t⟫)

/-- A curve with a derivative within `[a,b]` at every point of `[a,b]` is continuous there. -/
theorem continuousOn_of_hasDerivWithinAt {a b : ℝ} {J J' : ℝ → E}
    (hJ : ∀ t ∈ Icc a b, HasDerivWithinAt J (J' t) (Icc a b) t) : ContinuousOn J (Icc a b) :=
  fun t ht => (hJ t ht).continuousWithinAt

/-- The index form integrand is integrable on `[a,b]` when `C`, the fields and their derivative
curves are continuous on `[a,b]`. -/
theorem intervalIntegrable_integrand (C : ℝ → E →L[ℝ] E) {a b : ℝ} (hab : a ≤ b)
    {V V' W W' : ℝ → E} (hC : ContinuousOn C (Icc a b)) (hV : ContinuousOn V (Icc a b))
    (hV' : ContinuousOn V' (Icc a b)) (hW : ContinuousOn W (Icc a b))
    (hW' : ContinuousOn W' (Icc a b)) :
    IntervalIntegrable (fun t => ⟪V' t, W' t⟫ - ⟪C t (V t), W t⟫) MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact (hV'.inner hW').sub ((hC.clm_apply hV).inner hW)

/-- **Constancy of the Wronskian.** Let every `C(t)`, `t ∈ [a,b]`, be symmetric, and let `J, L`
solve `J'' = -C J`, `L'' = -C L` on `[a,b]`, with first derivatives `J', L'`. Then
`⟨J', L⟩ - ⟨J, L'⟩` takes the same value at every `t ∈ [a,b]` as at `a`.

The derivative of the Wronskian is `(⟨J', L'⟩ - ⟨C J, L⟩) - (⟨J', L'⟩ - ⟨J, C L⟩)`. The two
`⟨J', L'⟩` terms cancel and the remainder `-⟨C J, L⟩ + ⟨J, C L⟩` vanishes by the symmetry
hypothesis. No continuity of `C` is needed. -/
theorem wronskian_eq_left (C : ℝ → E →L[ℝ] E) {a b : ℝ} {J J' L L' : ℝ → E}
    (hC : ∀ t ∈ Icc a b, ∀ x y : E, ⟪C t x, y⟫ = ⟪x, C t y⟫)
    (hJ : ∀ t ∈ Icc a b, HasDerivWithinAt J (J' t) (Icc a b) t)
    (hJ' : ∀ t ∈ Icc a b, HasDerivWithinAt J' (-(C t (J t))) (Icc a b) t)
    (hL : ∀ t ∈ Icc a b, HasDerivWithinAt L (L' t) (Icc a b) t)
    (hL' : ∀ t ∈ Icc a b, HasDerivWithinAt L' (-(C t (L t))) (Icc a b) t) :
    ∀ t ∈ Icc a b, wronskian J J' L L' t = wronskian J J' L L' a := by
  have hderiv : ∀ t ∈ Icc a b, HasDerivWithinAt (wronskian J J' L L') 0 (Icc a b) t := by
    intro t ht
    rw [show wronskian J J' L L' = fun s => ⟪J' s, L s⟫ - ⟪J s, L' s⟫ from rfl]
    convert ((hJ' t ht).inner ℝ (hL t ht)).sub ((hJ t ht).inner ℝ (hL' t ht)) using 1
    rw [inner_neg_left, inner_neg_right, hC t ht (J t) (L t)]
    ring
  refine constant_of_has_deriv_right_zero (fun t ht => (hderiv t ht).continuousWithinAt) ?_
  intro t ht
  exact (hderiv t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)

/-- Two solutions of `J'' = -C J` (with `C` symmetric) that vanish together at `a` have zero
Wronskian on `[a,b]`: `⟨J', L⟩ = ⟨J, L'⟩` there. This is the identity that makes the two mixed
terms agree in the proof of the index lemma by a square. -/
theorem inner_deriv_eq_of_eq_zero (C : ℝ → E →L[ℝ] E) {a b : ℝ} {J J' L L' : ℝ → E}
    (hC : ∀ t ∈ Icc a b, ∀ x y : E, ⟪C t x, y⟫ = ⟪x, C t y⟫)
    (hJ : ∀ t ∈ Icc a b, HasDerivWithinAt J (J' t) (Icc a b) t)
    (hJ' : ∀ t ∈ Icc a b, HasDerivWithinAt J' (-(C t (J t))) (Icc a b) t)
    (hL : ∀ t ∈ Icc a b, HasDerivWithinAt L (L' t) (Icc a b) t)
    (hL' : ∀ t ∈ Icc a b, HasDerivWithinAt L' (-(C t (L t))) (Icc a b) t)
    (hJa : J a = 0) (hLa : L a = 0) :
    ∀ t ∈ Icc a b, ⟪J' t, L t⟫ = ⟪J t, L' t⟫ := by
  intro t ht
  have h := wronskian_eq_left C hC hJ hJ' hL hL' t ht
  simp only [wronskian, hJa, hLa, inner_zero_left, inner_zero_right, sub_zero] at h
  linarith

/-- **Endpoint pairing.** Let `a ≤ b`, let `C` be continuous on `[a,b]`, let `J` solve
`J'' = -C J` on `[a,b]` with first derivative `J'`, and let `W` be a `C¹` field on `[a,b]` with
derivative `W'`. Then `I(J,W) = ⟨J'(b), W(b)⟩ - ⟨J'(a), W(a)⟩`.

The integrand `⟨J', W'⟩ - ⟨C J, W⟩` is the derivative of `⟨J', W⟩`, by the Jacobi equation for
`J'`. Continuity of `C` and `W'` makes the integrand integrable, so the fundamental theorem of
calculus applies. Symmetry of `C` is not used. -/
theorem indexForm_jacobi_eq (C : ℝ → E →L[ℝ] E) {a b : ℝ} {J J' W W' : ℝ → E}
    (hab : a ≤ b) (hCc : ContinuousOn C (Icc a b))
    (hJ : ∀ t ∈ Icc a b, HasDerivWithinAt J (J' t) (Icc a b) t)
    (hJ' : ∀ t ∈ Icc a b, HasDerivWithinAt J' (-(C t (J t))) (Icc a b) t)
    (hW : ∀ t ∈ Icc a b, HasDerivWithinAt W (W' t) (Icc a b) t)
    (hW'c : ContinuousOn W' (Icc a b)) :
    indexForm C a b J J' W W' = ⟪J' b, W b⟫ - ⟪J' a, W a⟫ := by
  have hint := intervalIntegrable_integrand C hab hCc (continuousOn_of_hasDerivWithinAt hJ)
    (continuousOn_of_hasDerivWithinAt hJ') (continuousOn_of_hasDerivWithinAt hW) hW'c
  have hcont : ContinuousOn (fun t => ⟪J' t, W t⟫) (Icc a b) :=
    (continuousOn_of_hasDerivWithinAt hJ').inner (continuousOn_of_hasDerivWithinAt hW)
  have hderiv : ∀ t ∈ Ioo a b,
      HasDerivAt (fun t => ⟪J' t, W t⟫) (⟪J' t, W' t⟫ - ⟪C t (J t), W t⟫) t := by
    intro t ht
    have hn : Icc a b ∈ nhds t := Icc_mem_nhds ht.1 ht.2
    have h1 := (hJ' t (Ioo_subset_Icc_self ht)).hasDerivAt hn
    have h2 := (hW t (Ioo_subset_Icc_self ht)).hasDerivAt hn
    convert h1.inner ℝ h2 using 1
    rw [inner_neg_left]
    ring
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont hderiv hint

/-- **Splitting off the Jacobi field.** Let `a ≤ b`, let `C` be continuous on `[a,b]` with every
`C(t)` symmetric, let `J` solve `J'' = -C J` on `[a,b]`, and let `W` be a `C¹` field on `[a,b]`
with the same endpoint values, `W(a) = J(a)` and `W(b) = J(b)`. Then
`I(W,W) = I(J,J) + I(W - J, W - J)`.

Write `W = J + Z`. Pointwise, `|W'|² - ⟨C W, W⟩` is the `J` integrand plus the `Z` integrand plus
`2(⟨J', Z'⟩ - ⟨C J, Z⟩)`; symmetry of `C` is used to combine `⟨C Z, J⟩` with `⟨C J, Z⟩`. The
mixed integral is `I(J,Z) = ⟨J'(b), Z(b)⟩ - ⟨J'(a), Z(a)⟩` by `indexForm_jacobi_eq`, and it
vanishes because `Z` is zero at both ends. -/
theorem indexForm_eq_jacobi_add (C : ℝ → E →L[ℝ] E) {a b : ℝ} {J J' W W' : ℝ → E}
    (hab : a ≤ b) (hCc : ContinuousOn C (Icc a b))
    (hC : ∀ t ∈ Icc a b, ∀ x y : E, ⟪C t x, y⟫ = ⟪x, C t y⟫)
    (hJ : ∀ t ∈ Icc a b, HasDerivWithinAt J (J' t) (Icc a b) t)
    (hJ' : ∀ t ∈ Icc a b, HasDerivWithinAt J' (-(C t (J t))) (Icc a b) t)
    (hW : ∀ t ∈ Icc a b, HasDerivWithinAt W (W' t) (Icc a b) t)
    (hW'c : ContinuousOn W' (Icc a b)) (ha : W a = J a) (hb : W b = J b) :
    indexForm C a b W W' W W' =
      indexForm C a b J J' J J' + indexForm C a b (W - J) (W' - J') (W - J) (W' - J') := by
  have hJc := continuousOn_of_hasDerivWithinAt hJ
  have hJ'c := continuousOn_of_hasDerivWithinAt hJ'
  have hWc := continuousOn_of_hasDerivWithinAt hW
  have hZ : ∀ t ∈ Icc a b, HasDerivWithinAt (W - J) ((W' - J') t) (Icc a b) t :=
    fun t ht => (hW t ht).sub (hJ t ht)
  have hZ'c : ContinuousOn (W' - J') (Icc a b) := hW'c.sub hJ'c
  have hZc : ContinuousOn (W - J) (Icc a b) := hWc.sub hJc
  have hmixed : indexForm C a b J J' (W - J) (W' - J') = 0 := by
    rw [indexForm_jacobi_eq C hab hCc hJ hJ' hZ hZ'c]
    simp [ha, hb]
  have hpoint : EqOn (fun t => ⟪W' t, W' t⟫ - ⟪C t (W t), W t⟫)
      (fun t => (⟪J' t, J' t⟫ - ⟪C t (J t), J t⟫) +
        (⟪(W' - J') t, (W' - J') t⟫ - ⟪C t ((W - J) t), (W - J) t⟫) +
        2 * (⟪J' t, (W' - J') t⟫ - ⟪C t (J t), (W - J) t⟫)) (uIcc a b) := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    have h1 : ⟪W' t, J' t⟫ = ⟪J' t, W' t⟫ := real_inner_comm _ _
    have h2 : ⟪C t (W t), J t⟫ = ⟪C t (J t), W t⟫ := by
      rw [hC t ht, real_inner_comm]
    simp only [Pi.sub_apply, map_sub, inner_sub_left, inner_sub_right]
    linear_combination h1 - h2
  have iJ := intervalIntegrable_integrand C hab hCc hJc hJ'c hJc hJ'c
  have iZ := intervalIntegrable_integrand C hab hCc hZc hZ'c hZc hZ'c
  have iX := intervalIntegrable_integrand C hab hCc hJc hJ'c hZc hZ'c
  have hsplit := intervalIntegral.integral_congr (μ := MeasureTheory.volume) hpoint
  unfold indexForm at hmixed ⊢
  rw [hsplit, intervalIntegral.integral_add (iJ.add iZ) (iX.const_mul 2),
    intervalIntegral.integral_add iJ iZ, intervalIntegral.integral_const_mul, hmixed]
  ring

end RicciFlow.Geometry.Comparison.WronskianPairing
