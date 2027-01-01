/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! # Elementary steps in passing from finite sets to complete separable spaces

Source: Metric Geometry · Metric Measure Spaces, "Passing from finite sets to complete separable
spaces" (`metric-geometry/metric-measure-spaces/bridge-limits.html`, sections `#missing`,
`#cells`, `#anchor`, `#compact`).

Let `X` and `Y` be pseudo-metric spaces and `P = X × Y`. For points `p = (x, y)` and
`q = (x', y')` of `P` the page uses two quantities, defined here explicitly (Lean's own `dist`
on `X × Y` is the maximum of the two distances and is not used):

* the **distortion** `D(p, q) = |d_X(x, x') - d_Y(y, y')|` (`distortion`);
* the **sum distance** `ρ(p, q) = d_X(x, x') + d_Y(y, y')` (`sumDist`).

This file proves the following elementary steps of the page.

* Displacement bound: `|D(p', q') - D(p, q)| ≤ ρ(p, p') + ρ(q, q')`
  (`abs_distortion_sub_le`), and its consequence for a map `T` moving each point by at most `δ`
  in `ρ`: `D(T p, T q) ≤ D(p, q) + 2δ` (`distortion_map_le`, the first display of `#cells`).
* Diagonal fill (`#missing`): if `η` is a self-coupling of `ν` (both marginals equal `ν`), then
  `η + (p ↦ (p, p))_* ν'` is a self-coupling of `ν + ν'` with the same distortion integral,
  because `D(p, p) = 0` (`diagonalFill`). With `ν = ∑ mᵢ αᵢ|Kᵢ` and `ν' = ∑ mᵢ αᵢ|Kᵢᶜ` one has
  `ν + ν' = ∑ mᵢ αᵢ` (`sum_smul_restrict_add_sum_smul_restrict_compl`). Hence, if every
  self-coupling of the mixture `(∑ mᵢ)⁻¹ ∑ mᵢ αᵢ` has distortion integral at most `2C`, every
  self-coupling `η` of `∑ mᵢ αᵢ|Kᵢ` satisfies `∫ D dη ≤ 2C ∑ mᵢ`
  (`lintegral_distortion_le_of_test`). Integrals of `D` are lower Lebesgue integrals of
  `ENNReal.ofReal ∘ D`, so no integrability is needed.
* Return to the cell (second display of `#cells`): if `c ≤ w ∘ T + δ` pointwise, `δ ≥ 0`, the
  measure `β` has total mass at most `1` and `∫ w d(T_* β) ≤ C + δ`, then `∫ c dβ ≤ C + 2δ`
  (`integral_le_add_two_mul_of_le_comp`).
* Anchor (`#anchor`): if `a = α(K) > 0`, `c(o) ≤ c(p) + d` for `p ∈ K`, `∫_K c dα ≤ C + 2δ` and
  `δ ≤ 1`, then `c(o) ≤ (C + 2)/a + d` (`anchor_le`); with `d = diam K` this is the page's bound.
  If moreover `c(p) ≤ c(o) + ρ(p, o)` for all `p`, then `c(p) ≤ (C + 2)/a + d + ρ(p, o)`
  (`anchor_le_add_sumDist`), the pointwise bound used in `#compact`.

The covering by `δ`-balls, the lifting of couplings, the finite theorem, the one-bridge formula
and the compactness argument of the page are not proved here.
-/

open MeasureTheory
open scoped ENNReal

namespace RicciFlow.MeasureTheory.BridgeLimitSteps

variable {X Y : Type*}

section metric

variable [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- The distortion `D(p, q) = |d_X(p.1, q.1) - d_Y(p.2, q.2)|` of a pair of points of
`P = X × Y`: how much the two coordinate distances disagree. -/
def distortion (p q : X × Y) : ℝ := |dist p.1 q.1 - dist p.2 q.2|

/-- The sum distance `ρ(p, q) = d_X(p.1, q.1) + d_Y(p.2, q.2)` on `P = X × Y`. This is the
metric `ρ = d_X + d_Y` of the page, not Lean's `dist` on `X × Y` (which is the maximum). -/
def sumDist (p q : X × Y) : ℝ := dist p.1 q.1 + dist p.2 q.2

/-- The distortion vanishes on the diagonal: `D(p, p) = 0`. -/
theorem distortion_self (p : X × Y) : distortion p p = 0 := by
  simp [distortion]

/-- The distortion is symmetric: `D(p, q) = D(q, p)`. -/
theorem distortion_comm (p q : X × Y) : distortion p q = distortion q p := by
  simp [distortion, dist_comm]

/-- Displacement bound: moving `p` to `p'` and `q` to `q'` changes the distortion by at most
the two displacements measured in the sum distance,
`|D(p', q') - D(p, q)| ≤ ρ(p, p') + ρ(q, q')`.

Each coordinate distance changes by at most the two coordinate displacements (triangle
inequality in `X` and in `Y`), and `| |s'| - |s| | ≤ |s' - s|` for the difference
`s = d_X - d_Y`. -/
theorem abs_distortion_sub_le (p p' q q' : X × Y) :
    |distortion p' q' - distortion p q| ≤ sumDist p p' + sumDist q q' := by
  have h1 : |dist p'.1 q'.1 - dist p.1 q.1| ≤ dist p.1 p'.1 + dist q.1 q'.1 := by
    have ha := dist_triangle4 p.1 p'.1 q'.1 q.1
    have hb := dist_triangle4 p'.1 p.1 q.1 q'.1
    rw [dist_comm q'.1 q.1] at ha
    rw [dist_comm p'.1 p.1] at hb
    rw [abs_le]
    constructor <;> linarith
  have h2 : |dist p'.2 q'.2 - dist p.2 q.2| ≤ dist p.2 p'.2 + dist q.2 q'.2 := by
    have ha := dist_triangle4 p.2 p'.2 q'.2 q.2
    have hb := dist_triangle4 p'.2 p.2 q.2 q'.2
    rw [dist_comm q'.2 q.2] at ha
    rw [dist_comm p'.2 p.2] at hb
    rw [abs_le]
    constructor <;> linarith
  have h3 := abs_abs_sub_abs_le_abs_sub (dist p'.1 q'.1 - dist p'.2 q'.2)
    (dist p.1 q.1 - dist p.2 q.2)
  have h4 : |(dist p'.1 q'.1 - dist p'.2 q'.2) - (dist p.1 q.1 - dist p.2 q.2)| ≤
      sumDist p p' + sumDist q q' := by
    rw [abs_le] at h1 h2 ⊢
    unfold sumDist
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  exact h3.trans h4

/-- Moving every point by at most `δ` in the sum distance raises the distortion by at most
`2δ`: if `ρ(p, T p) ≤ δ` for all `p`, then `D(T p, T q) ≤ D(p, q) + 2δ`.
This is `abs_distortion_sub_le` with `p' = T p`, `q' = T q`. The checks file gives an example
(`X = ℝ`, `Y` a point) in which the bound holds with equality. -/
theorem distortion_map_le {T : X × Y → X × Y} {δ : ℝ} (hT : ∀ p, sumDist p (T p) ≤ δ)
    (p q : X × Y) : distortion (T p) (T q) ≤ distortion p q + 2 * δ := by
  have h := (abs_le.mp (abs_distortion_sub_le p (T p) q (T q))).2
  linarith [hT p, hT q]

variable [MeasurableSpace X] [MeasurableSpace Y]

/-- Diagonal fill. Let `η` be a self-coupling of a measure `ν` on `P` (both marginals of `η`
equal `ν`) and let `ν'` be any measure on `P`. Adding the image of `ν'` under the diagonal map
`p ↦ (p, p)` gives a self-coupling of `ν + ν'`, and the distortion integral does not change,
because the added mass lies on the diagonal where `D(p, p) = 0`. The integrals are lower
Lebesgue integrals of `ENNReal.ofReal (D z.1 z.2)`, so no integrability is assumed.

The marginal hypotheses are used only for the two marginal identities. -/
theorem diagonalFill {η : Measure ((X × Y) × (X × Y))} {ν ν' : Measure (X × Y)}
    (h₁ : η.map Prod.fst = ν) (h₂ : η.map Prod.snd = ν) :
    (η + ν'.map (fun p => (p, p))).map Prod.fst = ν + ν' ∧
    (η + ν'.map (fun p => (p, p))).map Prod.snd = ν + ν' ∧
    (∫⁻ z, ENNReal.ofReal (distortion z.1 z.2) ∂(η + ν'.map (fun p => (p, p)))) =
      ∫⁻ z, ENNReal.ofReal (distortion z.1 z.2) ∂η := by
  have hd : Measurable (fun p : X × Y => (p, p)) := measurable_id.prodMk measurable_id
  refine ⟨?_, ?_, ?_⟩
  · rw [Measure.map_add _ _ measurable_fst, h₁, Measure.map_map measurable_fst hd]
    congr 1
    exact Measure.map_id
  · rw [Measure.map_add _ _ measurable_snd, h₂, Measure.map_map measurable_snd hd]
    congr 1
    exact Measure.map_id
  · have h0 : (∫⁻ z, ENNReal.ofReal (distortion z.1 z.2) ∂ν'.map (fun p => (p, p))) = 0 := by
      refine le_antisymm ((lintegral_map_le _ hd.aemeasurable).trans ?_) bot_le
      simp [distortion_self]
    rw [lintegral_add_measure, h0, add_zero]

end metric

/-- Restricting each law to `Kᵢ` and to its complement and adding back recovers the mixture:
`∑ mᵢ αᵢ|Kᵢ + ∑ mᵢ αᵢ|Kᵢᶜ = ∑ mᵢ αᵢ`. Measurability of each `Kᵢ` is used in
`Measure.restrict_add_restrict_compl`. -/
theorem sum_smul_restrict_add_sum_smul_restrict_compl {P ι : Type*} [MeasurableSpace P]
    [Fintype ι] (α : ι → Measure P) (K : ι → Set P) (hK : ∀ i, MeasurableSet (K i))
    (m : ι → ℝ≥0∞) :
    (∑ i, m i • (α i).restrict (K i)) + (∑ i, m i • (α i).restrict (K i)ᶜ) =
      ∑ i, m i • α i := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← smul_add, Measure.restrict_add_restrict_compl (hK i)]

section metric

variable [PseudoMetricSpace X] [PseudoMetricSpace Y] [MeasurableSpace X] [MeasurableSpace Y]

/-- Testing part of a law (`#missing`). Fix finitely many measures `αᵢ` on `P`, measurable sets
`Kᵢ` and weights `mᵢ ∈ [0, ∞]` with `S = ∑ mᵢ < ∞`. Suppose every self-coupling `γ` of the
mixture `S⁻¹ ∑ mᵢ αᵢ` has distortion integral `∫ D dγ ≤ 2C`. Then every self-coupling `η` of
the partial measure `∑ mᵢ αᵢ|Kᵢ` (not renormalized) satisfies `∫ D dη ≤ 2C S`.

Proof: fill `η` on the diagonal with `∑ mᵢ αᵢ|Kᵢᶜ` (`diagonalFill`); this is a self-coupling of
`∑ mᵢ αᵢ` with the same distortion integral. If `S ≠ 0`, divide by `S` and apply the test.
If `S = 0`, the partial measure is zero, so `η` has total mass zero and the bound is trivial.
Integrals of `D` are lower Lebesgue integrals of `ENNReal.ofReal ∘ D`. -/
theorem lintegral_distortion_le_of_test {ι : Type*} [Fintype ι] (α : ι → Measure (X × Y))
    (K : ι → Set (X × Y)) (hK : ∀ i, MeasurableSet (K i)) (m : ι → ℝ≥0∞)
    (hm : (∑ i, m i) ≠ ∞) (C : ℝ≥0∞)
    (htest : ∀ γ : Measure ((X × Y) × (X × Y)),
      γ.map Prod.fst = (∑ i, m i)⁻¹ • (∑ i, m i • α i) →
      γ.map Prod.snd = (∑ i, m i)⁻¹ • (∑ i, m i • α i) →
      (∫⁻ z, ENNReal.ofReal (distortion z.1 z.2) ∂γ) ≤ 2 * C)
    (η : Measure ((X × Y) × (X × Y)))
    (h₁ : η.map Prod.fst = (∑ i, m i • (α i).restrict (K i)))
    (h₂ : η.map Prod.snd = (∑ i, m i • (α i).restrict (K i))) :
    (∫⁻ z, ENNReal.ofReal (distortion z.1 z.2) ∂η) ≤ 2 * C * (∑ i, m i) := by
  obtain ⟨hfst, hsnd, hI⟩ :=
    diagonalFill (ν' := ∑ i, m i • (α i).restrict (K i)ᶜ) h₁ h₂
  have hsum := sum_smul_restrict_add_sum_smul_restrict_compl α K hK m
  rcases eq_or_ne (∑ i, m i) 0 with h0 | h0
  · have hm0 : ∀ i, m i = 0 := fun i => (Finset.sum_eq_zero_iff.mp h0) i (Finset.mem_univ i)
    have hη : η = 0 := by
      rw [← Measure.measure_univ_eq_zero]
      have h := congrArg (fun μ : Measure (X × Y) => μ Set.univ) h₁
      simp only [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ,
        hm0, zero_smul, Finset.sum_const_zero, Measure.coe_zero, Pi.zero_apply] at h
      exact h
    simp [hη]
  · have key := htest ((∑ i, m i)⁻¹ • (η + (∑ i, m i • (α i).restrict (K i)ᶜ).map
        (fun p => (p, p))))
      (by rw [Measure.map_smul _ measurable_fst.aemeasurable, hfst, hsum])
      (by rw [Measure.map_smul _ measurable_snd.aemeasurable, hsnd, hsum])
    rw [lintegral_smul_measure, hI, smul_eq_mul] at key
    calc (∫⁻ z, ENNReal.ofReal (distortion z.1 z.2) ∂η)
        = (∑ i, m i) * ((∑ i, m i)⁻¹ * ∫⁻ z, ENNReal.ofReal (distortion z.1 z.2) ∂η) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel h0 hm, one_mul]
      _ ≤ (∑ i, m i) * (2 * C) := by gcongr
      _ = 2 * C * (∑ i, m i) := mul_comm _ _

end metric

section measure

variable [MeasurableSpace X] [MeasurableSpace Y]

/-- Returning from a center to its cell (second display of `#cells`). Let `β` be a measure on
`P` of total mass `β(P) ≤ 1`, `T : P → P` measurable (the assignment of a point to a center),
`δ ≥ 0`, and `c, w : P → ℝ` with `c(p) ≤ w(T p) + δ` for every `p`. If `c` is `β`-integrable,
`w` is integrable for the image measure `T_* β` and `∫ w d(T_* β) ≤ C + δ`, then
`∫ c dβ ≤ C + 2δ`.

The extra `δ` is `∫ δ dβ = δ β(P) ≤ δ`; this uses `δ ≥ 0` and `β(P) ≤ 1`. -/
theorem integral_le_add_two_mul_of_le_comp {β : Measure (X × Y)} (hβ : β Set.univ ≤ 1)
    {T : X × Y → X × Y} (hT : Measurable T) {c w : X × Y → ℝ} {δ C : ℝ} (hδ : 0 ≤ δ)
    (hc : Integrable c β) (hw : Integrable w (β.map T)) (hcw : ∀ p, c p ≤ w (T p) + δ)
    (hC : (∫ z, w z ∂(β.map T)) ≤ C + δ) : (∫ p, c p ∂β) ≤ C + 2 * δ := by
  have : IsFiniteMeasure β := ⟨hβ.trans_lt ENNReal.one_lt_top⟩
  have hwT : Integrable (fun p => w (T p)) β :=
    (integrable_map_measure hw.aestronglyMeasurable hT.aemeasurable).mp hw
  have hmap : (∫ z, w z ∂(β.map T)) = ∫ p, w (T p) ∂β :=
    integral_map hT.aemeasurable hw.aestronglyMeasurable
  have hreal : β.real Set.univ ≤ 1 := by
    have h := ENNReal.toReal_mono ENNReal.one_ne_top hβ
    rwa [ENNReal.toReal_one, ← measureReal_def] at h
  calc (∫ p, c p ∂β) ≤ ∫ p, (w (T p) + δ) ∂β :=
        integral_mono hc (hwT.add (integrable_const δ)) hcw
    _ = (∫ p, w (T p) ∂β) + β.real Set.univ * δ := by
        rw [integral_add hwT (integrable_const δ), integral_const, smul_eq_mul]
    _ ≤ C + δ + 1 * δ := by
        rw [← hmap]
        exact add_le_add hC (mul_le_mul_of_nonneg_right hreal hδ)
    _ = C + 2 * δ := by ring

/-- The anchor bound (`#anchor`). Let `α` be a measure on `P`, `K` a measurable set of positive
finite mass `a = α(K) > 0` (`α.real K` is the real number `α(K)`), `o` a point and `d` a real
number with `c(o) ≤ c(p) + d` for every `p ∈ K` (on the page `o ∈ K` and `d = diam K`). If
`c` is integrable on `K`, `∫_K c dα ≤ C + 2δ` and `δ ≤ 1`, then `c(o) ≤ (C + 2)/a + d`.

Proof: `a c(o) = ∫_K c(o) dα ≤ ∫_K (c + d) dα = ∫_K c dα + a d ≤ C + 2 + a d`; divide by `a`.
Positivity of `a` is needed: in Lean `x / 0 = 0` (see the checks file). -/
theorem anchor_le {α : Measure (X × Y)} {K : Set (X × Y)} (hKm : MeasurableSet K)
    (ha : 0 < α.real K) {c : X × Y → ℝ} {o : X × Y} {d C δ : ℝ}
    (hd : ∀ p ∈ K, c o ≤ c p + d) (hc : IntegrableOn c K α)
    (hK : (∫ p in K, c p ∂α) ≤ C + 2 * δ) (hδ : δ ≤ 1) : c o ≤ (C + 2) / α.real K + d := by
  have hfin : α K ≠ ∞ := by
    intro h
    simp [measureReal_def, h] at ha
  have hconst : ∀ r : ℝ, IntegrableOn (fun _ => r) K α := fun r => integrableOn_const hfin
  have h1 : (∫ _ in K, c o ∂α) ≤ ∫ p in K, (c p + d) ∂α :=
    setIntegral_mono_on (hconst _) (hc.add (hconst d)) hKm hd
  rw [setIntegral_const, integral_add hc (hconst d), setIntegral_const, smul_eq_mul,
    smul_eq_mul] at h1
  rw [div_add' _ _ _ ha.ne', le_div_iff₀ ha]
  linarith

end measure

section metric

variable [PseudoMetricSpace X] [PseudoMetricSpace Y] [MeasurableSpace X] [MeasurableSpace Y]

/-- The anchor bound with the Lipschitz step (`#anchor`, `#compact`): under the hypotheses of
`anchor_le`, if moreover `c(p) ≤ c(o) + ρ(p, o)` for every `p` (this follows from `c` being
`1`-Lipschitz for the sum distance `ρ`), then `c(p) ≤ (C + 2)/a + d + ρ(p, o)` for every `p`,
where `a = α(K)`. -/
theorem anchor_le_add_sumDist {α : Measure (X × Y)} {K : Set (X × Y)} (hKm : MeasurableSet K)
    (ha : 0 < α.real K) {c : X × Y → ℝ} {o : X × Y} {d C δ : ℝ}
    (hd : ∀ p ∈ K, c o ≤ c p + d) (hc : IntegrableOn c K α)
    (hK : (∫ p in K, c p ∂α) ≤ C + 2 * δ) (hδ : δ ≤ 1)
    (hLip : ∀ p, c p ≤ c o + sumDist p o) (p : X × Y) :
    c p ≤ (C + 2) / α.real K + d + sumDist p o := by
  have h := anchor_le hKm ha hd hc hK hδ
  linarith [hLip p]

end metric

end RicciFlow.MeasureTheory.BridgeLimitSteps
