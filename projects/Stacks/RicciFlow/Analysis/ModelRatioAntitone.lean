/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.Analysis.ModelSturm

/-! # The Bishop–Gromov density ratio against the model function `S_k`

Source: the Bishop–Gromov relative volume comparison (`harmonic-functions/volume.html`, item
`#proof`), with the model functions of
`threetheorems/riemannian-geometry/foundations/model-spaces/#lean-functions`.

Let `S_k` be the model function (`sin(√k t)/√k`, `t` or `sinh(√(-k) t)/√(-k)`), with
derivative `C_k`, as in `RicciFlow.Analysis.ModelSturm`. Fix `c` with `√k c ≤ π` when
`k > 0`, so that `S_k > 0` on `(0, c)`. Let `J > 0` be differentiable on `(0, c)` (in the
application, the Jacobian of the exponential map along a unit-speed geodesic, in polar
coordinates). Suppose the logarithmic derivatives compare as
`J'/J ≤ (n - 1) C_k/S_k = (n - 1) S_k'/S_k` on `(0, c)`. This is what Ricci curvature
`Ric ≥ (n - 1) k` gives through the Riccati inequality for the mean curvature of distance
spheres.

* `antitoneOn_div_S_pow`: the density ratio `J / S_k^(n-1)` is nonincreasing on `(0, c)`.
  Its derivative is `(J / S_k^(n-1)) (J'/J - (n - 1) C_k/S_k)`. The first factor is positive
  (because `J > 0` and `S_k > 0`) and the second is `≤ 0` by hypothesis.
* `le_S_pow_of_logDeriv_le`: if moreover `J(t)/t^(n-1) → 1` as `t → 0⁺` (the normalization
  of the Jacobian at the base point), then `J ≤ S_k^(n-1)` on `(0, c)`. Indeed
  `S_k(t)/t → 1`, so the nonincreasing ratio tends to `1` at `0⁺` and stays `≤ 1`.

The exponent `n - 1` is natural-number subtraction (for `n = 0` it is `0`). The general ratio
lemma for an arbitrary positive model `s` is a separate draft (`DensityRatio`); here the model
is `S_k` itself, and its positivity on `(0, c)` and its derivative `C_k` come from
`ModelSturm`.
-/

open Filter Topology Set

namespace RicciFlow.Analysis.ModelRatioAntitone

open RicciFlow.Analysis.ModelSturm

/-- **The density ratio against `S_k` is nonincreasing.** Let `√k c ≤ π` when `k > 0`, so that
the model function `S_k` is positive on `(0, c)`. Let `J > 0` have derivative `J'` on `(0, c)`
and suppose `J'/J ≤ (n - 1) C_k/S_k` there, where `C_k = S_k'`. Then `t ↦ J(t)/S_k(t)^(n-1)`
is nonincreasing on `(0, c)`.

The ratio has derivative `(J/S_k^(n-1)) (J'/J - (n - 1) C_k/S_k)`. Positivity of `J` and of
`S_k` (from `hc`) makes the first factor positive; `hlog` makes the second `≤ 0`. -/
theorem antitoneOn_div_S_pow {k c : ℝ} {J J' : ℝ → ℝ} (n : ℕ)
    (hc : 0 < k → Real.sqrt k * c ≤ Real.pi)
    (hJ : ∀ t ∈ Ioo 0 c, 0 < J t) (hJd : ∀ t ∈ Ioo 0 c, HasDerivAt J (J' t) t)
    (hlog : ∀ t ∈ Ioo 0 c, J' t / J t ≤ ((n - 1 : ℕ) : ℝ) * C k t / S k t) :
    AntitoneOn (fun t => J t / S k t ^ (n - 1)) (Ioo 0 c) := by
  set m := n - 1
  have hd : ∀ t ∈ Ioo 0 c, HasDerivAt (fun t => J t / S k t ^ m)
      (J t / S k t ^ m * (J' t / J t - (m : ℝ) * C k t / S k t)) t := by
    intro t ht
    have hS := (S_pos_of_mem_Ioo hc ht).ne'
    have h1 := (hJd t ht).div ((hasDerivAt_S k t).pow m) (pow_ne_zero m hS)
    convert h1 using 1
    have hJt := (hJ t ht).ne'
    simp only [Pi.pow_apply]
    rcases m with _ | m
    · field_simp
      simp only [CharP.cast_eq_zero, zero_mul, mul_zero, sub_zero]
      ring
    · rw [Nat.add_sub_cancel]
      field_simp
      push_cast
      ring
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioo 0 c)
    (f' := fun t => J t / S k t ^ m * (J' t / J t - (m : ℝ) * C k t / S k t))
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt) ?_ ?_
  · rw [interior_Ioo]; exact fun t ht => (hd t ht).hasDerivWithinAt
  · rw [interior_Ioo]
    intro t ht
    have hq : 0 < J t / S k t ^ m := div_pos (hJ t ht) (pow_pos (S_pos_of_mem_Ioo hc ht) m)
    exact mul_nonpos_of_nonneg_of_nonpos hq.le (sub_nonpos.2 (hlog t ht))

/-- **Bishop's pointwise comparison for the Jacobian.** Under the hypotheses of
`antitoneOn_div_S_pow`, suppose also that `J(t)/t^(n-1) → 1` as `t → 0⁺`. Then
`J(t) ≤ S_k(t)^(n-1)` for every `t ∈ (0, c)`.

The ratio `J/S_k^(n-1)` is nonincreasing (`antitoneOn_div_S_pow`). It equals
`(J(t)/t^(n-1)) / (S_k(t)/t)^(n-1)`, which tends to `1` at `0⁺` by the normalization and
`S_k(t)/t → 1` (`tendsto_S_div_self`). So at each `t ∈ (0, c)` the ratio is at most `1`, and
`S_k(t) > 0` turns this into the claim. -/
theorem le_S_pow_of_logDeriv_le {k c : ℝ} {J J' : ℝ → ℝ} (n : ℕ)
    (hc : 0 < k → Real.sqrt k * c ≤ Real.pi)
    (hJ : ∀ t ∈ Ioo 0 c, 0 < J t) (hJd : ∀ t ∈ Ioo 0 c, HasDerivAt J (J' t) t)
    (hlog : ∀ t ∈ Ioo 0 c, J' t / J t ≤ ((n - 1 : ℕ) : ℝ) * C k t / S k t)
    (h0 : Tendsto (fun t => J t / t ^ (n - 1)) (𝓝[>] 0) (𝓝 1)) :
    ∀ t ∈ Ioo 0 c, J t ≤ S k t ^ (n - 1) := by
  intro t ht
  have hanti := antitoneOn_div_S_pow n hc hJ hJd hlog
  have hSt := pow_pos (S_pos_of_mem_Ioo hc ht) (n - 1)
  -- The ratio tends to `1` at `0⁺`.
  have hlim : Tendsto (fun s => J s / S k s ^ (n - 1)) (𝓝[>] 0) (𝓝 1) := by
    have h := h0.div ((tendsto_S_div_self k).pow (n - 1)) (by simp)
    rw [one_pow, div_one] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs0 : (s : ℝ) ≠ 0 := ne_of_gt hs
    rw [Pi.div_apply, div_pow, div_div_div_cancel_right₀ (pow_ne_zero _ hs0)]
  -- Near `0⁺` the points lie in `(0, t]`, where the ratio is at least its value at `t`.
  have hle : J t / S k t ^ (n - 1) ≤ 1 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs
    exact hanti ⟨hs.1, hs.2.trans ht.2⟩ ht hs.2.le
  rwa [div_le_one hSt] at hle

end RicciFlow.Analysis.ModelRatioAntitone
