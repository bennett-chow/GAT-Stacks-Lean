/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.Geometry.Comparison.JacobiNormBound
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Continuous

/-! # Rauch comparison: behaviour at the base point and the ratio transfer

Source: `threetheorems/riemannian-geometry/foundations/rauch/` (the boundary behaviour of
`h = ‖J‖` needed for the test field `Y = h E`, and the step turning the index comparison into
monotonicity of `‖Ĵ‖/‖J‖`).

**Setting.** Let `J` be a curve in a real inner product space `E` (a Jacobi field written in a
parallel frame), continuous on `[0,b]` with `J(0) = 0`, with derivative `J'(t)` on `(0,b)`, and
with `J'(t) → w` as `t → 0⁺`. This holds for a `C²` solution of `J'' = -C(t)J` with
`J'(0) = w`; the Jacobi equation itself is not used here.

**Result 1 (`norm_boundary`).** `J` has right derivative `w` at `0`. The length `h(t) = ‖J(t)‖`
satisfies `h(t)/t → ‖w‖`, has right derivative `‖w‖` at `0`, has derivative
`h' = ⟪J, J'⟫/‖J‖` wherever `J ≠ 0`, and `⟪J, J'⟫/‖J‖ → ‖w‖` as `t → 0⁺`. So `h`, extended by
`h(0) = 0`, is `C¹` at the base point on any interval where `J` does not vanish. No hypothesis
`w ≠ 0` is needed: if `w = 0`, then `|⟪J, J'⟫|/‖J‖ ≤ ‖J'‖ → 0`, using Lean's `x / 0 = 0` at zeros
of `J`. In that case the quotient need not be a derivative of `h` at zeros of `J`: for
`J(t) = t³ sin(1/t)` (with `J(0) = 0`), `J' → 0` but `|J|` has corners at `1/(kπ)`. For Jacobi
fields the equation and uniqueness rule this out. If `w ≠ 0`, then `J(t) ≠ 0` for all small
`t > 0`, since `‖J(t)‖/t → ‖w‖ > 0`.

**Result 2 (`ratio_transfer`).** Let `f, g > 0` on `(0,b]`, continuous on `(0,b]` and
differentiable on `(0,b)`, with `f(t)/t → 1` and `g(t)/t → 1` as `t → 0⁺`. If the logarithmic
derivatives satisfy `f'/f ≤ g'/g` on `(0,b)`, then `g/f` is nondecreasing on `(0,b]`, tends to
`1` at `0⁺`, and so `f ≤ g` on `(0,b]`. Continuity at `b` is needed: with `b = 1`, `f(t) = t`,
and `g(t) = t` for `t < 1` but `g(1) = 1/2`, everything else holds and `f(1) > g(1)`.
In the Rauch theorem `f = ‖J‖/‖w‖`, `g = ‖Ĵ‖/‖ŵ‖`, and the index comparison supplies
`f'/f ≤ g'/g`.

**Proofs.** (1) The right derivative of `J` at `0` comes from the limit of `J'` (a mean value
argument, `hasDerivWithinAt_Ici_of_tendsto_deriv`). Then `J(t)/t → w`, so `‖J(t)‖/t → ‖w‖`.
For `t > 0`, `⟪J, J'⟫/‖J‖ = ⟪J/t, J'⟫/(‖J‖/t) → ⟪w, w⟫/‖w‖ = ‖w‖` when `w ≠ 0`.
(2) `(g/f)' = (g' f - g f')/f² = (g/f)(g'/g - f'/f) ≥ 0`. Also `g/f = (g/t)/(f/t) → 1`, and
monotonicity gives `g(t)/f(t) ≥ lim_{s→0⁺} g(s)/f(s) = 1`.
-/

open Filter Topology Set

namespace RicciFlow.Geometry.Comparison.RauchBoundary

open RicciFlow.Geometry.Comparison.JacobiNormBound

/-- **Boundary behaviour of the length of a Jacobi field.** Let `J : ℝ → E` be continuous on
`[0,b]` (`0 < b`) with `J(0) = 0`, derivative `J'(t)` on `(0,b)`, and `J'(t) → w` as `t → 0⁺`.
Then:
1. `J` has right derivative `w` at `0`;
2. `‖J(t)‖/t → ‖w‖` as `t → 0⁺`;
3. `t ↦ ‖J(t)‖` has right derivative `‖w‖` at `0`;
4. at `t ∈ (0,b)` with `J(t) ≠ 0`, `t ↦ ‖J(t)‖` has derivative `⟪J(t), J'(t)⟫/‖J(t)‖`;
5. `⟪J(t), J'(t)⟫/‖J(t)‖ → ‖w‖` as `t → 0⁺`.

Continuity at `0` and the limit of `J'` give item 1; `0 < b` makes `(0,b)` a right neighbourhood
of `0`. Item 5 does not need `w ≠ 0` (Cauchy–Schwarz handles `w = 0`). -/
theorem norm_boundary {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : ℝ) (J J' : ℝ → E) (w : E) (hb : 0 < b) (hJc : ContinuousOn J (Icc 0 b)) (hJ0 : J 0 = 0)
    (hJ' : ∀ t ∈ Ioo 0 b, HasDerivAt J (J' t) t) (hJ'w : Tendsto J' (𝓝[>] 0) (𝓝 w)) :
    HasDerivWithinAt J w (Ici 0) 0 ∧
    Tendsto (fun t => ‖J t‖ / t) (𝓝[>] 0) (𝓝 ‖w‖) ∧
    HasDerivWithinAt (fun t => ‖J t‖) ‖w‖ (Ici 0) 0 ∧
    (∀ t ∈ Ioo 0 b, J t ≠ 0 →
      HasDerivAt (fun s => ‖J s‖) (inner ℝ (J t) (J' t) / ‖J t‖) t) ∧
    Tendsto (fun t => inner ℝ (J t) (J' t) / ‖J t‖) (𝓝[>] 0) (𝓝 ‖w‖) := by
  have hIoo : Ioo 0 b ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hb
  have hJw : HasDerivWithinAt J w (Ici 0) 0 := by
    refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioo 0 b)
      (fun t ht => (hJ' t ht).differentiableAt.differentiableWithinAt)
      ((hJc 0 ⟨le_rfl, hb.le⟩).mono Ioo_subset_Icc_self) hIoo ?_
    refine hJ'w.congr' ?_
    filter_upwards [hIoo] with t ht
    exact (hJ' t ht).deriv.symm
  -- `J(t)/t → w` as `t → 0⁺`.
  have hslope : Tendsto (fun t : ℝ => t⁻¹ • J t) (𝓝[>] 0) (𝓝 w) := by
    have h := (hasDerivWithinAt_iff_tendsto_slope.1 hJw).mono_left
      (nhdsWithin_mono _ fun x (hx : (0 : ℝ) < x) => ⟨le_of_lt hx, ne_of_gt hx⟩)
    refine h.congr' ?_
    filter_upwards with t
    simp [slope, hJ0]
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hnorm : Tendsto (fun t => ‖J t‖ / t) (𝓝[>] 0) (𝓝 ‖w‖) := by
    refine hslope.norm.congr' ?_
    filter_upwards [hpos] with t ht
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.le), inv_mul_eq_div]
  refine ⟨hJw, hnorm, hasDerivWithinAt_norm_zero hJ0 hJw,
    fun t ht h0 => hasDerivAt_norm (hJ' t ht) h0, ?_⟩
  by_cases hw : w = 0
  · subst hw
    rw [norm_zero]
    refine squeeze_zero_norm' ?_ (by simpa using hJ'w.norm)
    filter_upwards with t
    rw [norm_div, norm_norm]
    refine div_le_of_le_mul₀ (norm_nonneg _) (norm_nonneg _) ?_
    rw [mul_comm]
    exact norm_inner_le_norm _ _
  · have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw
    have h := (hslope.inner hJ'w).div hslope.norm hwpos.ne'
    rw [real_inner_self_eq_norm_sq, sq, mul_div_assoc, div_self hwpos.ne', mul_one] at h
    refine h.congr' ?_
    filter_upwards [hpos] with t ht
    change inner ℝ (t⁻¹ • J t) (J' t) / ‖t⁻¹ • J t‖ = _
    rw [real_inner_smul_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.le),
      mul_div_mul_left _ _ (inv_ne_zero ht.ne')]

/-- **Transfer of a logarithmic-derivative comparison to the ratio.** Let `f, g > 0` on `(0,b]`,
continuous there, differentiable on `(0,b)` with derivatives `f'`, `g'`, and normalized by
`f(t)/t → 1`, `g(t)/t → 1` as `t → 0⁺`. If `f'/f ≤ g'/g` on `(0,b)`, then `g/f` is
nondecreasing on `(0,b]`, `g/f → 1` as `t → 0⁺`, and `f ≤ g` on `(0,b]`.

Positivity of `f` and `g` gives `(g/f)' = (f g/f²)(g'/g - f'/f) ≥ 0`; the normalizations give
the limit `1`; positivity of `f` turns `g/f ≥ 1` into `f ≤ g`. -/
theorem ratio_transfer (b : ℝ) (f f' g g' : ℝ → ℝ)
    (hf : ∀ t ∈ Ioc 0 b, 0 < f t) (hg : ∀ t ∈ Ioc 0 b, 0 < g t)
    (hfc : ContinuousOn f (Ioc 0 b)) (hgc : ContinuousOn g (Ioc 0 b))
    (hf' : ∀ t ∈ Ioo 0 b, HasDerivAt f (f' t) t)
    (hg' : ∀ t ∈ Ioo 0 b, HasDerivAt g (g' t) t)
    (hcomp : ∀ t ∈ Ioo 0 b, f' t / f t ≤ g' t / g t)
    (hflim : Tendsto (fun t => f t / t) (𝓝[>] 0) (𝓝 1))
    (hglim : Tendsto (fun t => g t / t) (𝓝[>] 0) (𝓝 1)) :
    MonotoneOn (fun t => g t / f t) (Ioc 0 b) ∧
    Tendsto (fun t => g t / f t) (𝓝[>] 0) (𝓝 1) ∧
    ∀ t ∈ Ioc 0 b, f t ≤ g t := by
  have hmono : MonotoneOn (fun t => g t / f t) (Ioc 0 b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 b)
      (hgc.div hfc fun t ht => (hf t ht).ne') ?_ ?_
    · rw [interior_Ioc]
      intro t ht
      exact ((hg' t ht).div (hf' t ht)
        (hf t (Ioo_subset_Ioc_self ht)).ne').differentiableAt.differentiableWithinAt
    · rw [interior_Ioc]
      intro t ht
      have hft := hf t (Ioo_subset_Ioc_self ht)
      have hgt := hg t (Ioo_subset_Ioc_self ht)
      rw [show (fun t => g t / f t) = g / f from rfl, ((hg' t ht).div (hf' t ht) hft.ne').deriv]
      have h := hcomp t ht
      rw [div_le_div_iff₀ hft hgt] at h
      exact div_nonneg (by linarith) (sq_nonneg _)
  have hlim : Tendsto (fun t => g t / f t) (𝓝[>] 0) (𝓝 1) := by
    have h := hglim.div hflim one_ne_zero
    rw [div_one] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : (0 : ℝ) < t)
    exact div_div_div_cancel_right₀ ht.ne' _ _
  refine ⟨hmono, hlim, fun t ht => ?_⟩
  have h1 : 1 ≤ g t / f t := by
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs
    exact hmono ⟨hs.1, hs.2.le.trans ht.2⟩ ht hs.2.le
  rwa [le_div_iff₀ (hf t ht), one_mul] at h1

end RicciFlow.Geometry.Comparison.RauchBoundary
