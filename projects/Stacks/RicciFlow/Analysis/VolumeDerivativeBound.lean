/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import RicciFlow.Analysis.DensityRatio

/-! # Almost-everywhere derivative bound for a volume function

Real-variable step behind the shell estimate in the Bishop–Gromov argument
(`harmonic-functions/volume.html#shell`).

Let `n` be a natural number and let `V : (0, ∞) → ℝ` be a function (the volume `V(R)` of the
ball of radius `R`) whose ratio `V(R) / Rⁿ` is nonincreasing on `(0, ∞)`. The pointwise
statement `RicciFlow.Analysis.DensityRatio.deriv_le_of_antitoneOn_div_pow` says that
`V'(s) ≤ n V(s) / s` at every `s > 0` where `V` is differentiable. This module removes the
differentiability assumption in two forms.

* **No regularity assumed.** The ratio `g(R) = V(R) / Rⁿ` is monotone, so by Lebesgue's theorem
  on monotone functions it is differentiable at almost every `s > 0`. There `V = g · Rⁿ` is
  differentiable too, and the pointwise bound applies. Hence `V` is differentiable at almost
  every `s > 0` with `V'(s) ≤ n V(s) / s`.
* **Primitive of a density.** If moreover `V(b) - V(a) = ∫ₐᵇ v` for all `a, b > 0` with `v`
  locally integrable on `(0, ∞)` (in the geometric case `v(r)` is the area of the sphere of
  radius `r`), then by the Lebesgue differentiation theorem `V'(s) = v(s)` for almost every
  `s > 0`, so `v(s) ≤ n V(s) / s` for almost every `s > 0`.
-/

namespace RicciFlow.Analysis.VolumeDerivativeBound

open MeasureTheory Set Filter
open scoped Topology

/-- **Almost-everywhere derivative bound.** Let `V : ℝ → ℝ` be such that the ratio
`V(R) / Rⁿ` is nonincreasing on `(0, ∞)`. Then for almost every `s > 0` (Lebesgue measure),
`V` is differentiable at `s` and `V'(s) ≤ n V(s) / s`.
No continuity or absolute continuity of `V` is assumed. The ratio `g = V / Rⁿ` is monotone on
`(0, ∞)`, so by Lebesgue's theorem (`MonotoneOn.ae_differentiableWithinAt_of_mem`, applied to
`-g`) it is differentiable at almost every `s > 0`; since `(0, ∞)` is open, this is
differentiability at `s`. Then `V = g · Rⁿ` near `s` is differentiable at `s`, and the
pointwise bound `deriv_le_of_antitoneOn_div_pow` gives the inequality. -/
theorem ae_deriv_le_of_antitoneOn_div_pow {V : ℝ → ℝ} (n : ℕ)
    (hV : AntitoneOn (fun R => V R / R ^ n) (Ioi 0)) :
    ∀ᵐ s, 0 < s → DifferentiableAt ℝ V s ∧ deriv V s ≤ n * V s / s := by
  have hmono : MonotoneOn (fun R => -(V R / R ^ n)) (Ioi 0) :=
    fun x hx y hy hxy => neg_le_neg (hV hx hy hxy)
  filter_upwards [hmono.ae_differentiableWithinAt_of_mem] with s hs hpos
  have hneg : DifferentiableAt ℝ (fun R => -(V R / R ^ n)) s :=
    (hs hpos).differentiableAt (Ioi_mem_nhds hpos)
  have hg : DifferentiableAt ℝ (fun R => V R / R ^ n) s := by
    simpa using hneg.neg
  have hVd : DifferentiableAt ℝ V s := by
    refine (hg.mul (differentiableAt_pow n)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hpos] with R hR
    have hR' : R ^ n ≠ 0 := pow_ne_zero n (ne_of_gt hR)
    simp only [Pi.mul_apply]
    field_simp
  exact ⟨hVd, DensityRatio.deriv_le_of_antitoneOn_div_pow n hV hpos hVd.hasDerivAt⟩

/-- **Almost-everywhere bound for the density of a primitive.** Let `v` be locally integrable on
`(0, ∞)` and let `V` be a primitive of `v` there: `∫ₐᵇ v = V(b) - V(a)` for all `a, b > 0`.
If `V(R) / Rⁿ` is nonincreasing on `(0, ∞)`, then for almost every `s > 0`, `V` has derivative
`v(s)` at `s` and `v(s) ≤ n V(s) / s`.
Local integrability is used on the compact intervals `[1/(k+1), k+1]`, where the Lebesgue
differentiation theorem (`IntervalIntegrable.ae_hasDerivAt_integral`) shows that
`x ↦ ∫ₛˣ v` has derivative `v(s)` at almost every `s`; a countable union over `k` covers
`(0, ∞)`. The primitive hypothesis identifies `V` with `V(s) + ∫ₛˣ v` near `s`, and the
pointwise bound `deriv_le_of_antitoneOn_div_pow` finishes. Without local integrability the
interval integral could take its junk value `0`, and `v` need not be the derivative of `V`. -/
theorem ae_hasDerivAt_le_of_primitive {V v : ℝ → ℝ} (n : ℕ) (hv : LocallyIntegrableOn v (Ioi 0))
    (hV : ∀ a b : ℝ, 0 < a → 0 < b → ∫ t in a..b, v t = V b - V a)
    (hanti : AntitoneOn (fun R => V R / R ^ n) (Ioi 0)) :
    ∀ᵐ s, 0 < s → HasDerivAt V (v s) s ∧ v s ≤ n * V s / s := by
  have hint : ∀ k : ℕ, IntervalIntegrable v volume ((k : ℝ) + 1)⁻¹ ((k : ℝ) + 1) := by
    intro k
    refine IntegrableOn.intervalIntegrable (hv.integrableOn_compact_subset ?_ isCompact_uIcc)
    intro x hx
    have h0 : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    have h1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rcases hx with ⟨hx1, _⟩
    exact lt_of_lt_of_le (lt_min h0 h1) hx1
  have key := ae_all_iff.2 fun k => (hint k).ae_hasDerivAt_integral
  filter_upwards [key] with s hs hpos
  obtain ⟨k, hk⟩ := exists_nat_gt (max s s⁻¹)
  have hk1 : s ≤ (k : ℝ) + 1 := by linarith [le_max_left s s⁻¹]
  have hk2 : ((k : ℝ) + 1)⁻¹ ≤ s := by
    have : s⁻¹ ≤ (k : ℝ) + 1 := by linarith [le_max_right s s⁻¹]
    exact inv_le_of_inv_le₀ hpos this
  have hmem : s ∈ uIcc ((k : ℝ) + 1)⁻¹ ((k : ℝ) + 1) := by
    rw [uIcc_of_le (hk2.trans hk1)]
    exact ⟨hk2, hk1⟩
  have hd := ((hs k hmem s hmem).const_add (V s))
  have hVd : HasDerivAt V (v s) s := by
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hpos] with x hx
    rw [hV s x hpos hx]
    ring
  exact ⟨hVd, DensityRatio.deriv_le_of_antitoneOn_div_pow n hanti hpos hVd⟩

end RicciFlow.Analysis.VolumeDerivativeBound
