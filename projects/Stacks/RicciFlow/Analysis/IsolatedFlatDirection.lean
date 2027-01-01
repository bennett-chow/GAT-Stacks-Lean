/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # A unique harmonic map with a flat direction: the scalar steps

Source page: `/geometric-analysis/harmonic-maps/isolated.html`, "Arbitrarily slow convergence to
a unique harmonic map" (items `#energy`, `#kernel`, `#phase`, `#proof`, `#quotient`,
`#quantifiers`, `#theorem`). The page builds closed manifolds `M`, `N` and maps
`F_r([x, y]) = [(r, x), y]` whose heat flow converges to a harmonic map `f = F_0` more slowly
than a prescribed rate. Two qualifications are essential. For each prescribed positive
`η(t) → 0` the manifolds and the initial map may depend on `η`. And `F_0` is the unique
harmonic map *in the free homotopy class of that initial map*: the half-turn gives another
harmonic map in a different class. This file proves the finite-dimensional and one-variable
steps of that argument. The manifolds, the harmonic-map equation, the heat flow and the
uniqueness argument are *not proved here*.

* **Energy gap and flat second variation** (`#energy`, `#kernel`). On the neck the metric is
  `dr² + a(r)² dθ²`, and the page computes `E(F_r) − E(f) = (V/2)(a(r)² − 1)` with `V` the
  volume of the domain. We study the function `energyGap V a r = (V/2)(a r² − 1)` of one real
  variable: it is positive when `V > 0` and `a r > 1` (`energyGap_pos`), its derivative is
  `V a(r) a'(r)` (`energyGap_hasDerivAt`), and its second derivative at `0` is
  `V (a'(0)² + a(0) a''(0))` (`deriv_deriv_energyGap_zero`). For the explicit profile
  `a(r) = √(1 + r⁴)` (`witness`) we have `a(0) = 1`, `a'(0) = a''(0) = 0`, `a(r) > 1` for
  `r ≠ 0`, so the gap has a strict minimum `0` at `r = 0` with zero second derivative
  (`flat_strict_min`). This profile is the `k = 2` collar profile `a_k = √(1 + r^{2k})` of
  `RicciFlow.Analysis.CollarClocks` (the related development, `deriv_deriv_profile_zero` there); it is
  redefined here, not imported.
* **Phase test** (`#phase`). An angular shift `β` gives a well-defined map on the quotients only
  if `x + β ≡ x − β (mod 2π)`, that is `β ≡ 0` or `β ≡ π` (`phase_test`); the widget's
  60° shift gives the different angles 60° and 300° (`phase_sixty`).
* **The two involutions** (`#proof`, `#quotient`). In neck coordinates `(r, θ) ∈ ℝ × ℝ/2πℤ`,
  `R(r, θ) = (r, −θ)` (`reflect`) and `σ(r, θ) = (−r, θ + π)` (`neckSwap`) are involutions;
  `R` fixes `(r, 0)` while `σ` has no fixed point. The identifications
  `(x, y) ∼ (−x, σ y)` of `M` (`domainInv`) and `(z, y) ∼ (R z, σ y)` of `N` (`targetInv`)
  are fixed-point-free involutions, and the lifted map `((x, y) ↦ ((r, x + β), y))`
  (`shiftedMap`) intertwines them exactly when `β = 0` or `β = π`
  (`shiftedMap_equivariant_iff`); for `β = 0` this is the well-definedness of `F_r`
  (`liftMap_equivariant`). Here `Σ` is modelled by its neck coordinates only.
* **Order of quantifiers** (`#quantifiers`). For a distance `d(t) ≥ 0` tending to `0`, the pace
  `η(t) = √(d(t)) + 1/(1 + t)` is positive, tends to `0`, and `d/η ≤ √d`, so `d/η → 0`
  (`tendsto_div_pace`): a flow fixed first is not slower than every rate.
* **The model `x⁴`** (`#theorem`). `s ↦ s⁴` has a strict minimum at `0` (`quartic_pos`) and
  zero second derivative there (`deriv_deriv_quartic_zero`).
-/

namespace RicciFlow.Analysis.IsolatedFlatDirection

open Filter Topology

/-! ### Energy gap and the flat second variation -/

/-- The energy gap `E(F_r) − E(f) = (V/2)(a(r)² − 1)` of the page's item `#energy`, as a
function of the neck height `r`. Here `V` is the volume of the domain and `a` the neck profile
of the metric `dr² + a(r)² dθ²`; the page has `a(0) = 1`, so the gap vanishes at `r = 0`. -/
noncomputable def energyGap (V : ℝ) (a : ℝ → ℝ) (r : ℝ) : ℝ := V / 2 * (a r ^ 2 - 1)

/-- The energy strictly increases under a radial shift: if the volume `V` is positive and the
neck circle at height `r` is longer than the central one (`a r > 1`), the gap is positive. -/
theorem energyGap_pos {V : ℝ} (hV : 0 < V) {a : ℝ → ℝ} {r : ℝ} (ha : 1 < a r) :
    0 < energyGap V a r :=
  mul_pos (by positivity) (by nlinarith)

/-- First variation of the energy gap: if `a` has derivative `a'` at `r`, the gap has
derivative `V a(r) a'` there (half of `V` times the derivative `2 a a'` of `a²`). -/
theorem energyGap_hasDerivAt (V : ℝ) {a : ℝ → ℝ} {a' r : ℝ} (ha : HasDerivAt a a' r) :
    HasDerivAt (energyGap V a) (V * a r * a') r := by
  have e : energyGap V a = fun x => V / 2 * (a x * a x - 1) := by
    funext x
    rw [energyGap, sq]
  rw [e]
  convert ((ha.mul ha).sub_const 1).const_mul (V / 2) using 1
  ring

/-- Second variation of the energy gap at the central circle (`#kernel`):
`(d²/dr²)|_{r=0} (V/2)(a(r)² − 1) = V (a'(0)² + a(0) a''(0))`.
Hypotheses: `a` has derivative `a' r` at every `r` near `0` (this identifies the first
derivative of the gap near `0`), and `a'` has derivative `a''` at `0`. -/
theorem deriv_deriv_energyGap_zero (V : ℝ) {a a' : ℝ → ℝ} {a'' : ℝ}
    (ha : ∀ᶠ r in 𝓝 0, HasDerivAt a (a' r) r) (ha' : HasDerivAt a' a'' 0) :
    deriv (deriv (energyGap V a)) 0 = V * (a' 0 ^ 2 + a 0 * a'') := by
  have h1 : deriv (energyGap V a) =ᶠ[𝓝 0] fun r => V * a r * a' r :=
    ha.mono fun r hr => (energyGap_hasDerivAt V hr).deriv
  rw [h1.deriv_eq]
  have ha0 : HasDerivAt a (a' 0) 0 := ha.self_of_nhds
  have h2 : HasDerivAt (fun r => V * a r * a' r) (V * a' 0 * a' 0 + V * a 0 * a'') 0 :=
    (ha0.const_mul V).mul ha'
  rw [h2.deriv]
  ring

/-- The explicit neck profile `a(r) = √(1 + r⁴)`: even, `a(0) = 1`, `a'(0) = a''(0) = 0`, and
`a(r) > 1` for `r ≠ 0`. It is the `k = 2` collar profile of the related development (`CollarClocks.profile 2`,
whose second derivative at `0` is computed there as `deriv_deriv_profile_zero`). -/
noncomputable def witness (r : ℝ) : ℝ := Real.sqrt (1 + r ^ 4)

/-- The profile is even. -/
theorem witness_neg (r : ℝ) : witness (-r) = witness r := by
  rw [witness, witness, show (-r) ^ 4 = r ^ 4 by ring]

/-- The central circle has radius `a(0) = 1`. -/
theorem witness_zero : witness 0 = 1 := by
  simp [witness]

/-- Off the central circle the profile exceeds one, since `r⁴ > 0` for `r ≠ 0`. -/
theorem one_lt_witness {r : ℝ} (hr : r ≠ 0) : 1 < witness r := by
  rw [witness, Real.lt_sqrt zero_le_one]
  have : 0 < r ^ 4 := Even.pow_pos (by decide) hr
  linarith

/-- First derivative of the profile: `a'(r) = 2 r³ / a(r)` (from `(a²)' = 4 r³`). -/
theorem witness_hasDerivAt (r : ℝ) : HasDerivAt witness (2 * r ^ 3 / witness r) r := by
  have hpos : 0 < 1 + r ^ 4 := by positivity
  have hs : 0 < Real.sqrt (1 + r ^ 4) := Real.sqrt_pos.2 hpos
  refine (((hasDerivAt_pow 4 r).const_add 1).sqrt hpos.ne').congr_deriv ?_
  rw [witness, div_eq_div_iff (by positivity) hs.ne']
  simp only [Nat.reduceSub, Nat.cast_ofNat]
  ring

/-- The derivative `r ↦ 2 r³ / a(r)` of the profile has derivative `0` at `r = 0`, by the
quotient rule: the numerator and its derivative `6 r²` both vanish at `0`, and `a(0) = 1`. -/
theorem witnessDeriv_hasDerivAt_zero :
    HasDerivAt (fun r => 2 * r ^ 3 / witness r) 0 0 := by
  have hn : HasDerivAt (fun r : ℝ => 2 * r ^ 3) (2 * ((3 : ℕ) * (0 : ℝ) ^ (3 - 1))) 0 :=
    (hasDerivAt_pow 3 (0 : ℝ)).const_mul 2
  have h := hn.div (witness_hasDerivAt 0) (by rw [witness_zero]; exact one_ne_zero)
  convert h using 1
  simp

/-- `a'(0) = 0`. -/
theorem deriv_witness_zero : deriv witness 0 = 0 := by
  rw [(witness_hasDerivAt 0).deriv]
  simp

/-- `a''(0) = 0`: the profile is flat to second order at the central circle. -/
theorem deriv_deriv_witness_zero : deriv (deriv witness) 0 = 0 := by
  have h : deriv witness = fun r => 2 * r ^ 3 / witness r :=
    funext fun r => (witness_hasDerivAt r).deriv
  rw [h]
  exact witnessDeriv_hasDerivAt_zero.deriv

/-- The flat direction for the explicit profile `a(r) = √(1 + r⁴)` and a positive volume `V`:
the energy gap vanishes at `r = 0`, is positive for every `r ≠ 0` (a strict minimum), and has
zero second derivative at `0`, since `V (a'(0)² + a(0) a''(0)) = V (0 + 1 · 0) = 0`. -/
theorem flat_strict_min {V : ℝ} (hV : 0 < V) :
    energyGap V witness 0 = 0 ∧ (∀ r : ℝ, r ≠ 0 → 0 < energyGap V witness r) ∧
      deriv (deriv (energyGap V witness)) 0 = 0 := by
  refine ⟨by simp [energyGap, witness_zero], fun r hr => energyGap_pos hV (one_lt_witness hr),
    ?_⟩
  rw [deriv_deriv_energyGap_zero V (a' := fun r => 2 * r ^ 3 / witness r)
    (Eventually.of_forall witness_hasDerivAt) witnessDeriv_hasDerivAt_zero]
  simp

/-! ### The phase test -/

/-- The phase test of `#phase`: comparing the two proposed images of a point under the shifted
map, one has angle `x + β` and the other `x − β`; they agree modulo `2π` exactly when
`2β ≡ 0`, i.e. `β ≡ 0` or `β ≡ π` (`Real.Angle.two_nsmul_eq_zero_iff`). -/
theorem phase_test (x β : ℝ) :
    ((x + β : ℝ) : Real.Angle) = ((x - β : ℝ) : Real.Angle) ↔
      (β : Real.Angle) = 0 ∨ (β : Real.Angle) = (Real.pi : Real.Angle) := by
  rw [Real.Angle.coe_add, Real.Angle.coe_sub, sub_eq_add_neg, add_right_inj,
    eq_neg_iff_add_eq_zero, ← two_nsmul, Real.Angle.two_nsmul_eq_zero_iff]

/-- The widget's instance: at `x = 0` the shift `β = π/3` (60°) gives the angles `π/3` and
`−π/3 ≡ 5π/3` (60° and 300°), which are different points of the circle. -/
theorem phase_sixty :
    ((0 + Real.pi / 3 : ℝ) : Real.Angle) ≠ ((0 - Real.pi / 3 : ℝ) : Real.Angle) ∧
      ((0 - Real.pi / 3 : ℝ) : Real.Angle) = ((5 * Real.pi / 3 : ℝ) : Real.Angle) := by
  have hpi := Real.pi_pos
  have hb : -Real.pi < Real.pi / 3 ∧ Real.pi / 3 ≤ Real.pi := by
    constructor <;> linarith
  refine ⟨?_, ?_⟩
  · rw [Ne, phase_test]
    rintro (h | h)
    · have h' := congrArg Real.Angle.toReal h
      rw [Real.Angle.toReal_coe_eq_self_iff.2 hb, Real.Angle.toReal_zero] at h'
      linarith
    · have h' := congrArg Real.Angle.toReal h
      rw [Real.Angle.toReal_coe_eq_self_iff.2 hb, Real.Angle.toReal_pi] at h'
      linarith
  · rw [show (5 * Real.pi / 3 : ℝ) = (0 - Real.pi / 3) + 2 * Real.pi by ring,
      Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]

/-! ### The two involutions and the well-defined maps -/

/-- The reflection `R(r, θ) = (r, −θ)` of the neck of `S`, in coordinates `(r, θ)` with `θ`
an angle. -/
noncomputable def reflect (p : ℝ × Real.Angle) : ℝ × Real.Angle := (p.1, -p.2)

/-- The involution `σ(r, θ) = (−r, θ + π)` of the neck of `Σ`: it swaps the two ends and turns
by a half-turn. -/
noncomputable def neckSwap (p : ℝ × Real.Angle) : ℝ × Real.Angle := (-p.1, p.2 + Real.pi)

/-- `R` is an involution. -/
theorem reflect_reflect (p : ℝ × Real.Angle) : reflect (reflect p) = p := by
  simp [reflect]

/-- `R` fixes the points `(r, 0)`. -/
theorem reflect_fixed (r : ℝ) : reflect (r, 0) = (r, 0) := by
  simp [reflect]

/-- `σ` is an involution, since `π + π = 2π ≡ 0`. -/
theorem neckSwap_neckSwap (p : ℝ × Real.Angle) : neckSwap (neckSwap p) = p := by
  simp [neckSwap, add_assoc, Real.Angle.coe_pi_add_coe_pi]

/-- `σ` has no fixed point: even when `r = −r` the angle changes by `π ≢ 0`. -/
theorem neckSwap_ne (p : ℝ × Real.Angle) : neckSwap p ≠ p := fun h =>
  Real.Angle.pi_ne_zero (by simpa [neckSwap] using congrArg Prod.snd h)

/-- The identification `(x, y) ∼ (−x, σ y)` defining `M = (S¹ × Σ)/∼`; `x` is an angle and `y`
lies in the neck coordinates of `Σ`. -/
noncomputable def domainInv (p : Real.Angle × (ℝ × Real.Angle)) :
    Real.Angle × (ℝ × Real.Angle) :=
  (-p.1, neckSwap p.2)

/-- The identification `(z, y) ∼ (R z, σ y)` defining `N = (S × Σ)/∼`, in neck coordinates. -/
noncomputable def targetInv (q : (ℝ × Real.Angle) × (ℝ × Real.Angle)) :
    (ℝ × Real.Angle) × (ℝ × Real.Angle) :=
  (reflect q.1, neckSwap q.2)

/-- The lift `(x, y) ↦ ((r, x + β), y)` of the map `F_r` shifted by the angle `β`; for `β = 0`
it is the lift of `F_r([x, y]) = [(r, x), y]`. -/
noncomputable def shiftedMap (r : ℝ) (β : Real.Angle) (p : Real.Angle × (ℝ × Real.Angle)) :
    (ℝ × Real.Angle) × (ℝ × Real.Angle) :=
  ((r, p.1 + β), p.2)

/-- The domain identification is an involution. -/
theorem domainInv_domainInv (p : Real.Angle × (ℝ × Real.Angle)) :
    domainInv (domainInv p) = p := by
  simp [domainInv, neckSwap_neckSwap]

/-- The domain identification has no fixed point (because `σ` has none). -/
theorem domainInv_ne (p : Real.Angle × (ℝ × Real.Angle)) : domainInv p ≠ p := fun h =>
  neckSwap_ne p.2 (congrArg Prod.snd h)

/-- The target identification is an involution. -/
theorem targetInv_targetInv (q : (ℝ × Real.Angle) × (ℝ × Real.Angle)) :
    targetInv (targetInv q) = q := by
  simp [targetInv, reflect_reflect, neckSwap_neckSwap]

/-- The target identification has no fixed point (because `σ` has none), although `R` does. -/
theorem targetInv_ne (q : (ℝ × Real.Angle) × (ℝ × Real.Angle)) : targetInv q ≠ q := fun h =>
  neckSwap_ne q.2 (congrArg Prod.snd h)

/-- The phase test for the lifted maps: the shifted lift sends the two representatives
`(x, y)` and `(−x, σ y)` of a point of `M` to the two representatives of one point of `N`, for
every point, exactly when `β = 0` or `β = π`. Evaluating at `x = 0` gives `β = −β`. -/
theorem shiftedMap_equivariant_iff (r : ℝ) (β : Real.Angle) :
    (∀ p : Real.Angle × (ℝ × Real.Angle),
      shiftedMap r β (domainInv p) = targetInv (shiftedMap r β p)) ↔
    β = 0 ∨ β = (Real.pi : Real.Angle) := by
  constructor
  · intro h
    have h0 := congrArg (fun q => q.1.2) (h (0, (0, 0)))
    simp only [shiftedMap, domainInv, targetInv, reflect, neg_zero, zero_add] at h0
    rw [← Real.Angle.two_nsmul_eq_zero_iff, two_nsmul]
    exact eq_neg_iff_add_eq_zero.1 h0
  · rintro (rfl | rfl) p
    · simp [shiftedMap, domainInv, targetInv, reflect]
    · simp only [shiftedMap, domainInv, targetInv, reflect, neg_add, Real.Angle.neg_coe_pi]

/-- The map `F_r([x, y]) = [(r, x), y]` is well defined: the image `((r, −x), σ y)` of the other
representative `(−x, σ y)` is the target identification of `((r, x), y)`. -/
theorem liftMap_equivariant (r : ℝ) (p : Real.Angle × (ℝ × Real.Angle)) :
    shiftedMap r 0 (domainInv p) = targetInv (shiftedMap r 0 p) :=
  (shiftedMap_equivariant_iff r 0).2 (Or.inl rfl) p

/-! ### The order of quantifiers -/

/-- The pace `η(t) = √(d(t)) + 1/(1 + t)` of `#quantifiers`, built from a distance function
`d` after the flow is fixed. -/
noncomputable def pace (d : ℝ → ℝ) (t : ℝ) : ℝ := Real.sqrt (d t) + 1 / (1 + t)

/-- The pace is positive for `t ≥ 0`, whatever `d` is (the term `1/(1 + t)` is positive). -/
theorem pace_pos (d : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 < pace d t := by
  have h1 : 0 < 1 / (1 + t) := one_div_pos.2 (by linarith)
  have h2 := Real.sqrt_nonneg (d t)
  unfold pace
  linarith

/-- If `d(t) → 0` then the pace `η(t) → 0` (continuity of `√` at `0`, and `1/(1 + t) → 0`). -/
theorem tendsto_pace {d : ℝ → ℝ} (hd : Tendsto d atTop (𝓝 0)) :
    Tendsto (pace d) atTop (𝓝 0) := by
  have h1 := (Real.continuous_sqrt.tendsto 0).comp hd
  rw [Real.sqrt_zero] at h1
  have h2 : Tendsto (fun t : ℝ => 1 / (1 + t)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left atTop 1 tendsto_id)
  have h3 := h1.add h2
  rw [add_zero] at h3
  exact h3

/-- The key comparison `d/η ≤ √d` for `d(t) ≥ 0` and `t ≥ 0`: indeed `η ≥ √d`, so
`√d · η ≥ √d · √d = d`. -/
theorem div_pace_le_sqrt {d : ℝ → ℝ} {t : ℝ} (hd : 0 ≤ d t) (ht : 0 ≤ t) :
    d t / pace d t ≤ Real.sqrt (d t) := by
  rw [div_le_iff₀ (pace_pos d ht)]
  have h1 : 0 < 1 / (1 + t) := one_div_pos.2 (by linarith)
  calc d t = Real.sqrt (d t) * Real.sqrt (d t) := (Real.mul_self_sqrt hd).symm
    _ ≤ Real.sqrt (d t) * pace d t :=
      mul_le_mul_of_nonneg_left (by unfold pace; linarith) (Real.sqrt_nonneg _)

/-- The order of quantifiers is essential (`#quantifiers`): if a distance `d(t)` is eventually
nonnegative and tends to `0`, then `d/η → 0` for the pace `η = √d + 1/(1 + t)`, by squeezing
`0 ≤ d/η ≤ √d`. So no fixed convergent flow is slower than every rate. -/
theorem tendsto_div_pace {d : ℝ → ℝ} (hd0 : ∀ᶠ t in atTop, 0 ≤ d t)
    (hd : Tendsto d atTop (𝓝 0)) : Tendsto (fun t => d t / pace d t) atTop (𝓝 0) := by
  have hs := (Real.continuous_sqrt.tendsto 0).comp hd
  rw [Real.sqrt_zero] at hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs ?_ ?_
  · filter_upwards [hd0, eventually_ge_atTop 0] with t h0 ht
    exact div_nonneg h0 (pace_pos d ht).le
  · filter_upwards [hd0, eventually_ge_atTop 0] with t h0 ht
    exact div_pace_le_sqrt h0 ht

/-! ### The model `x⁴` -/

/-- `s ↦ s⁴` has a strict global minimum `0` at `s = 0`: `s⁴ > 0` for `s ≠ 0`. -/
theorem quartic_pos {s : ℝ} (hs : s ≠ 0) : 0 < s ^ 4 :=
  Even.pow_pos (by decide) hs

/-- The second derivative of `s ↦ s⁴` at `0` is `12 · 0² = 0`: a unique minimum need not be
detected by the second derivative. -/
theorem deriv_deriv_quartic_zero : deriv (deriv fun s : ℝ => s ^ 4) 0 = 0 := by
  have h : deriv (fun s : ℝ => s ^ 4) = fun s => ((4 : ℕ) : ℝ) * s ^ (4 - 1) :=
    funext fun s => (hasDerivAt_pow 4 s).deriv
  rw [h, ((hasDerivAt_pow (4 - 1) (0 : ℝ)).const_mul ((4 : ℕ) : ℝ)).deriv]
  simp

end RicciFlow.Analysis.IsolatedFlatDirection
