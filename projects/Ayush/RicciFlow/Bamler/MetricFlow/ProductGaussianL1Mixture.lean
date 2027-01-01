/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ProductGaussianTwoPoint
import RicciFlow.Bamler.MetricFlow.GaussianReduction

/-!
# The Gaussian mixture lemma

Write `Φ` for Bamler's profile, `φ = Φ'` and `K = Φ⁻¹` on `(0, 1)`. For `c ≥ 0` the function
`p ↦ Φ(K(p) + c)` is concave on `(0, 1)`: its derivative is `exp(-(2K(p)c + c²)/4)`, which is
nonincreasing. Jensen's inequality (in its tangent-line form) then gives the **mixture lemma**
(`gaussianQuantileReal_integral_shift_le`): for every probability measure `μ`, every measurable
`φ` and `c ≥ 0`,

`K(∫ Φ(φ + c) dμ) ≤ K(∫ Φ(φ) dμ) + c`.

Consequences:
* pointwise bounds `φ₁ ≤ φ₂ + c` give `K(∫ Φ(φ₁)) ≤ K(∫ Φ(φ₂)) + c`;
* integrating out one variable preserves Lipschitz constants in the other variable
  (`lipschitzWith_gaussianQuantileReal_integral`).

These are the one-factor steps of the Gaussian law for the `ℓ¹` product of metric flows
(`ProductFlowL1.lean`).
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace Bamler

/-- The shifted profile `p ↦ Φ(K(p) + c)`. -/
def gaussianShift (c p : ℝ) : ℝ := gaussianProfile (gaussianQuantileReal p + c)

/-- The derivative `exp(-(2K(p)c + c²)/4)` of the shifted profile. -/
def gaussianShiftSlope (c p : ℝ) : ℝ :=
  Real.exp (-(2 * gaussianQuantileReal p * c + c ^ 2) / 4)

/-- The shifted profile has derivative `exp(-(2K(p)c + c²)/4)` on `(0, 1)`. -/
theorem hasDerivAt_gaussianShift (c : ℝ) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (gaussianShift c) (gaussianShiftSlope c p) p := by
  have hK := hasDerivAt_gaussianQuantileReal_slope hp
  have h := (hasDerivAt_gaussianProfile_density (gaussianQuantileReal p + c)).comp p
    (hK.add_const c)
  have hs : Real.sqrt (4 * Real.pi) ≠ 0 := by positivity
  have he : gaussianShiftSlope c p =
      gaussianDensity (gaussianQuantileReal p + c) * gaussianQuantileSlope p := by
    unfold gaussianShiftSlope gaussianDensity gaussianQuantileSlope
    rw [mul_mul_mul_comm, inv_mul_cancel₀ hs, one_mul, ← Real.exp_add]
    congr 1
    ring
  rw [he]
  exact h

/-- For `c ≥ 0` the derivative of the shifted profile is nonincreasing on `(0, 1)`. -/
theorem gaussianShiftSlope_anti {c : ℝ} (hc : 0 ≤ c) {p q : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    (hq : q ∈ Ioo (0 : ℝ) 1) (hpq : p ≤ q) : gaussianShiftSlope c q ≤ gaussianShiftSlope c p := by
  unfold gaussianShiftSlope
  apply Real.exp_le_exp.mpr
  have := mul_le_mul_of_nonneg_right (monotoneOn_gaussianQuantileReal hp hq hpq) hc
  linarith

/-- The tangent-line inequality for the concave shifted profile. -/
theorem gaussianShift_le_tangent {c : ℝ} (hc : 0 ≤ c) {m y : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) :
    gaussianShift c y ≤ gaussianShift c m + gaussianShiftSlope c m * (y - m) := by
  have hd (q : ℝ) (hq : q ∈ Ioo (0 : ℝ) 1) := hasDerivAt_gaussianShift c hq
  rcases le_total m y with hmy | hym
  · have hsub : Icc m y ⊆ Ioo 0 1 := fun q hq => ⟨hm.1.trans_le hq.1, hq.2.trans_lt hy.2⟩
    have h := (convex_Icc m y).image_sub_le_mul_sub_of_deriv_le
      (fun q hq => (hd q (hsub hq)).continuousAt.continuousWithinAt)
      (fun q hq => (hd q (hsub (interior_subset hq))).differentiableAt.differentiableWithinAt)
      (C := gaussianShiftSlope c m) (fun q hq => by
        rw [interior_Icc] at hq
        rw [(hd q (hsub (Ioo_subset_Icc_self hq))).deriv]
        exact gaussianShiftSlope_anti hc hm (hsub (Ioo_subset_Icc_self hq)) hq.1.le)
      m ⟨le_rfl, hmy⟩ y ⟨hmy, le_rfl⟩ hmy
    linarith
  · have hsub : Icc y m ⊆ Ioo 0 1 := fun q hq => ⟨hy.1.trans_le hq.1, hq.2.trans_lt hm.2⟩
    have h := (convex_Icc y m).mul_sub_le_image_sub_of_le_deriv
      (fun q hq => (hd q (hsub hq)).continuousAt.continuousWithinAt)
      (fun q hq => (hd q (hsub (interior_subset hq))).differentiableAt.differentiableWithinAt)
      (C := gaussianShiftSlope c m) (fun q hq => by
        rw [interior_Icc] at hq
        rw [(hd q (hsub (Ioo_subset_Icc_self hq))).deriv]
        exact gaussianShiftSlope_anti hc (hsub (Ioo_subset_Icc_self hq)) hm hq.2.le)
      y ⟨le_rfl, hym⟩ m ⟨hym, le_rfl⟩ hym
    linarith

/-- Profiles of measurable functions are integrable against probability measures. -/
theorem integrable_gaussianProfile_comp {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {φ : X → ℝ} (hφ : Measurable φ) :
    Integrable (fun x => gaussianProfile (φ x)) μ :=
  Integrable.of_bound (continuous_gaussianProfile.measurable.comp hφ).aestronglyMeasurable 1
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_le]
      have h := gaussianProfile_mem_Ioo (φ x)
      constructor <;> linarith [h.1, h.2])

/-- **The mixture lemma.** For a probability measure `μ`, a measurable `φ` and `c ≥ 0`,
`K(∫ Φ(φ + c) dμ) ≤ K(∫ Φ(φ) dμ) + c`. -/
theorem gaussianQuantileReal_integral_shift_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {φ : X → ℝ} (hφ : Measurable φ) {c : ℝ} (hc : 0 ≤ c) :
    gaussianQuantileReal (∫ x, gaussianProfile (φ x + c) ∂μ) ≤
      gaussianQuantileReal (∫ x, gaussianProfile (φ x) ∂μ) + c := by
  set m := ∫ x, gaussianProfile (φ x) ∂μ with hmdef
  have hm : m ∈ Ioo (0 : ℝ) 1 := integral_gaussianProfile_mem_Ioo μ hφ
  have hφc : Measurable fun x => φ x + c := hφ.add_const c
  have hpt (x : X) : gaussianProfile (φ x + c) ≤
      gaussianShift c m + gaussianShiftSlope c m * (gaussianProfile (φ x) - m) := by
    have h := gaussianShift_le_tangent hc hm (gaussianProfile_mem_Ioo (φ x))
    rwa [gaussianShift, gaussianQuantileReal_gaussianProfile] at h
  have hint1 := integrable_gaussianProfile_comp μ hφc
  have hint2 := integrable_gaussianProfile_comp μ hφ
  have hg : Integrable (fun x => gaussianShift c m +
      gaussianShiftSlope c m * (gaussianProfile (φ x) - m)) μ :=
    (integrable_const _).add ((hint2.sub (integrable_const m)).const_mul _)
  have haff : ∫ x, (gaussianShift c m +
      gaussianShiftSlope c m * (gaussianProfile (φ x) - m)) ∂μ = gaussianShift c m := by
    have hsub : Integrable (fun x => gaussianShiftSlope c m * (gaussianProfile (φ x) - m)) μ :=
      (hint2.sub (integrable_const m)).const_mul _
    rw [integral_add (integrable_const _) hsub, integral_const_mul,
      integral_sub hint2 (integrable_const m), ← hmdef]
    simp
  have hle : ∫ x, gaussianProfile (φ x + c) ∂μ ≤
      gaussianProfile (gaussianQuantileReal m + c) := by
    have h := integral_mono hint1 hg hpt
    rw [haff] at h
    exact h
  have hmem := integral_gaussianProfile_mem_Ioo μ hφc
  have hK := monotoneOn_gaussianQuantileReal hmem (gaussianProfile_mem_Ioo _) hle
  rwa [gaussianQuantileReal_gaussianProfile] at hK

/-- Pointwise bounds `φ₁ ≤ φ₂ + c` with `c ≥ 0` give `K(∫ Φ(φ₁)) ≤ K(∫ Φ(φ₂)) + c`. -/
theorem gaussianQuantileReal_integral_le_of_le_add {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {φ₁ φ₂ : X → ℝ} (h₁ : Measurable φ₁)
    (h₂ : Measurable φ₂) {c : ℝ} (hc : 0 ≤ c) (h : ∀ x, φ₁ x ≤ φ₂ x + c) :
    gaussianQuantileReal (∫ x, gaussianProfile (φ₁ x) ∂μ) ≤
      gaussianQuantileReal (∫ x, gaussianProfile (φ₂ x) ∂μ) + c := by
  have hle : ∫ x, gaussianProfile (φ₁ x) ∂μ ≤ ∫ x, gaussianProfile (φ₂ x + c) ∂μ :=
    integral_mono (integrable_gaussianProfile_comp μ h₁)
      (integrable_gaussianProfile_comp μ (h₂.add_const c))
      fun x => strictMono_gaussianProfile.monotone (h x)
  exact (monotoneOn_gaussianQuantileReal (integral_gaussianProfile_mem_Ioo μ h₁)
    (integral_gaussianProfile_mem_Ioo μ (h₂.add_const c)) hle).trans
    (gaussianQuantileReal_integral_shift_le μ h₂ hc)

/-- **Integrating out a variable preserves Lipschitz constants.** If `f x y` is `L`-Lipschitz in
`x` for each `y` and measurable in `y`, then `x ↦ K(∫ Φ(f x y) dν(y))` is `L`-Lipschitz for every
probability measure `ν`. -/
theorem lipschitzWith_gaussianQuantileReal_integral {X Y : Type*} [PseudoMetricSpace X]
    [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν] {f : X → Y → ℝ} {L : NNReal}
    (hL : ∀ y, LipschitzWith L fun x => f x y) (hm : ∀ x, Measurable (f x)) :
    LipschitzWith L fun x => gaussianQuantileReal (∫ y, gaussianProfile (f x y) ∂ν) := by
  apply LipschitzWith.of_dist_le_mul
  intro x x'
  have hc : 0 ≤ (L : ℝ) * dist x x' := mul_nonneg L.coe_nonneg dist_nonneg
  have hb (a b : X) (y : Y) : f a y ≤ f b y + L * dist a b := by
    have h := (hL y).dist_le_mul a b
    rw [Real.dist_eq] at h
    linarith [le_abs_self (f a y - f b y)]
  have h1 := gaussianQuantileReal_integral_le_of_le_add ν (hm x) (hm x') hc (hb x x')
  have h2 := gaussianQuantileReal_integral_le_of_le_add ν (hm x') (hm x) hc
    (fun y => by rw [dist_comm]; exact hb x' x y)
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith

end Bamler
