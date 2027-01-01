/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Distribution.TentBlock

/-! # Spatial tests of the tent-averaged potential

Integrating by parts in space leaves the potential against a signed
weight supported in the chart. The weight may depend on the test and
direction, and its L¹ norm need not be uniform across tests.
-/

open Filter Set MeasureTheory
open scoped Topology ContDiff

namespace Real

/-- The triangular probability average, pairing the two halves. -/
noncomputable def tentValue (u : ℝ → ℝ) (d : ℝ) : ℝ :=
  (∫ r in (0 : ℝ)..d, (d - r) * (u r + u (-r))) / d ^ 2

/-- A uniform error in values passes to this average without any division
by a small radius in the final estimate. -/
theorem abs_tentValue_sub_le {d a e : ℝ} {u : ℝ → ℝ} (hd : 0 < d)
    (hc : ContinuousOn u (Icc (-d) d)) (h : ∀ r ∈ Icc (-d) d, |u r - a| ≤ e) :
    |tentValue u d - a| ≤ e := by
  have plus : Icc 0 d ⊆ Icc (-d) d := fun r hr => ⟨by linarith [hr.1], hr.2⟩
  have minus : MapsTo (fun r => -r) (Icc 0 d) (Icc (-d) d) := by
    rintro r ⟨b, c⟩
    exact ⟨by dsimp; linarith, by dsimp; linarith⟩
  have hint : IntervalIntegrable (fun r => (d - r) * (u r + u (-r))) volume 0 d := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hd.le]
    exact (continuous_const.sub continuous_id').continuousOn.mul
      ((hc.mono plus).add (hc.comp continuous_neg.continuousOn minus))
  have lin (b : ℝ) : IntervalIntegrable (fun r => (d - r) * (2 * b)) volume 0 d :=
    ((continuous_const.sub continuous_id').mul continuous_const).intervalIntegrable _ _
  have val (b : ℝ) : (∫ r in (0 : ℝ)..d, (d - r) * (2 * b)) = b * d ^ 2 := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub
      (continuous_const.intervalIntegrable _ _) (continuous_id'.intervalIntegrable _ _),
      intervalIntegral.integral_const, integral_id, smul_eq_mul]
    ring
  have lo := intervalIntegral.integral_mono_on hd.le (lin (a - e)) hint
    (fun r hr => mul_le_mul_of_nonneg_left
      (by linarith [(abs_le.mp (h r (plus hr))).1, (abs_le.mp (h _ (minus hr))).1])
      (sub_nonneg.mpr hr.2))
  have hi := intervalIntegral.integral_mono_on hd.le hint (lin (a + e))
    (fun r hr => mul_le_mul_of_nonneg_left
      (by linarith [(abs_le.mp (h r (plus hr))).2, (abs_le.mp (h _ (minus hr))).2])
      (sub_nonneg.mpr hr.2))
  rw [val] at lo hi
  unfold tentValue
  rw [abs_le]
  constructor <;> linarith [(le_div_iff₀ (by positivity : 0 < d ^ 2)).mpr lo,
    (div_le_iff₀ (by positivity : 0 < d ^ 2)).mpr hi]

end Real

namespace MeasureTheory

/-- Spatial convergence after moving both derivatives onto a fixed test.
Only require the value estimates where the signed weight is nonzero. -/
theorem tendsto_integral_tentValue {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ρ F : X → ℝ} {u : ℕ → X → ℝ → ℝ} {d e : ℕ → ℝ} {L : ℝ}
    (hρ : Integrable ρ μ) (hF : Integrable (fun x => ρ x * F x) μ)
    (hd : Tendsto d atTop (𝓝 0)) (he : Tendsto e atTop (𝓝 0))
    (nodes : ∀ᶠ i in atTop, 0 < d i ∧
      Integrable (fun x => ρ x * Real.tentValue (u i x) (d i)) μ ∧
      ∀ x, ρ x ≠ 0 → ContinuousOn (u i x) (Icc (-(d i)) (d i)) ∧
        |u i x 0 - F x| ≤ e i ∧
        ∀ r ∈ Icc (-(d i)) (d i), |u i x r - u i x 0| ≤ L * d i) :
    Tendsto (fun i => ∫ x, ρ x * Real.tentValue (u i x) (d i) ∂μ) atTop
      (𝓝 (∫ x, ρ x * F x ∂μ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have lim := ((he.add (hd.const_mul L)).mul_const (∫ x, |ρ x| ∂μ))
  rw [mul_zero, add_zero, zero_mul] at lim
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ lim
  filter_upwards [nodes] with i hi
  rw [← integral_sub hi.2.1 hF, ← integral_const_mul]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono (hi.2.1.sub hF).norm (hρ.abs.const_mul _)
  intro x
  simp only [Pi.sub_apply, Real.norm_eq_abs, ← mul_sub, abs_mul]
  by_cases hx : ρ x = 0
  · simp [hx]
  obtain ⟨cont, err, var⟩ := hi.2.2 x hx
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right (Real.abs_tentValue_sub_le hi.1 cont ?_) (abs_nonneg _)
  intro r hr
  linarith [abs_sub_le (u i x r) (u i x 0) (F x), var r hr]

end MeasureTheory

namespace MeasureTheory

/-- An input criterion using all three value formulas. The fixed spatial
background is `b`. After spatial integration by parts `ρ` is a signed test
weight. The mixed entry only requires weak convergence against derivatives. -/
theorem HasPositiveBlockLimit.of_potentials {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsLocallyFiniteMeasure μ] {U : Set E} {B : ℝ}
    {u : ℕ → E → ℝ → ℝ} {d : ℕ → ℝ} {F f : E → ℝ} {g : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hd : Tendsto d atTop (𝓝 0))
    (diag : ∀ᶠ i in atTop, ∀ y ∈ U, Real.tentDiagonal (u i y) (d i) ≤ B / 8)
    (tests : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∀ y, 0 ≤ φ y) → (∫ y, φ y ∂μ) = 1 → ∀ v : E,
      ∃ (b L : ℝ) (ρ : E → ℝ) (e : ℕ → ℝ),
        Integrable ρ μ ∧ Integrable (fun y => ρ y * F y) μ ∧
        b + (∫ y, ρ y * F y ∂μ) = (∫ y, φ y * g y v v ∂μ) ∧
        Tendsto e atTop (𝓝 0) ∧
        (∀ᶠ i in atTop, 0 < d i ∧
          Integrable (fun y => ρ y * Real.tentValue (u i y) (d i)) μ ∧
          ∀ y, ρ y ≠ 0 → ContinuousOn (u i y) (Icc (-(d i)) (d i)) ∧
            |u i y 0 - F y| ≤ e i ∧
            ∀ r ∈ Icc (-(d i)) (d i), |u i y r - u i y 0| ≤ L * d i) ∧
        Tendsto (fun i => ∫ y, fderiv ℝ φ y v * Real.tentSlope (u i y) (d i) ∂μ)
          atTop (𝓝 (∫ y, fderiv ℝ φ y v * f y ∂μ)) ∧
        (∀ᶠ i in atTop, Integrable (fun y => φ y * Real.tentDiagonal (u i y) (d i)) μ) ∧
        ∀ s : ℝ, ∀ᶠ i in atTop,
          0 ≤ (b + ∫ y, ρ y * Real.tentValue (u i y) (d i) ∂μ) / 2 +
            s * (∫ y, fderiv ℝ φ y v * Real.tentSlope (u i y) (d i) ∂μ) +
            4 * s ^ 2 * ∫ y, φ y * Real.tentDiagonal (u i y) (d i) ∂μ) :
    HasPositiveBlockLimit μ U (fun i y => Real.tentSlope (u i y) (d i)) f g B := by
  apply HasPositiveBlockLimit.of_tent diag
  intro φ hφ hc hs hp hi v
  obtain ⟨b, L, ρ, e, hρ, hF, eq, he, nodes, mixed, intD, pos⟩ := tests φ hφ hc hs hp hi v
  refine ⟨fun i => b + ∫ y, ρ y * Real.tentValue (u i y) (d i) ∂μ, ?_, mixed, intD, pos⟩
  rw [← eq]
  exact (tendsto_integral_tentValue hρ hF hd he nodes).const_add b

end MeasureTheory
