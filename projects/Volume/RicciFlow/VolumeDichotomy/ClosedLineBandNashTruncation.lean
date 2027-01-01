/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLineQuantitativeNashTruncation

/-! # Removing the density cutoff from the time-averaged pointed entropy

The time slices may have different spaces and different transition measures.
Time measurability of the two scalar means and a common second-moment bound
suffice for a quantitative estimate on any finite time band.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RicciFlow.VolumeDichotomy

/-- The time integral of the truncation error is at most the time-band
measure times the common square-moment bound divided by the cutoff height. -/
theorem closedLine_band_nash_truncation_error {T : Type*} [MeasurableSpace T]
    (ν : Measure T) [IsFiniteMeasure ν] {X : T → Type*} [∀ t, MeasurableSpace (X t)]
    (μ : ∀ t, Measure (X t)) [∀ t, IsProbabilityMeasure (μ t)] (F : ∀ t, X t → ℝ)
    {B L δ : ℝ} (moments : ∀ᵐ t ∂ν, MemLp (F t) 2 (μ t) ∧ (∫ x, F t x ^ 2 ∂μ t) ≤ B)
    (hL : 0 < L) (hδ : 0 < δ) (small : δ + δ ≤ Real.exp (-L)) :
    let m (t : T) := ∫ x, F t x ∂μ t
    let u (t : T) := ∫ x, positiveSourceTimeTransition δ δ (Real.exp (-F t x)) * F t x ∂μ t
    AEStronglyMeasurable m ν → AEStronglyMeasurable u ν →
      |(∫ t, u t ∂ν) - ∫ t, m t ∂ν| ≤ ν.real univ * (B / L) := by
  intro m u hm hu
  have err : ∀ᵐ t ∂ν, |u t - m t| ≤ B / L := moments.mono fun t h =>
    closedLine_uniform_nash_truncation_error (μ t) (F t) h.1 h.2 hL hδ small
  have mi : Integrable m ν := by
    apply Integrable.of_bound hm (1 + B)
    filter_upwards [moments] with t ht
    rw [Real.norm_eq_abs]
    calc
      |m t| ≤ ∫ x, |F t x| ∂μ t := abs_integral_le_integral_abs
      _ ≤ ∫ x, 1 + F t x ^ 2 ∂μ t :=
        integral_mono (ht.1.integrable (by norm_num)).abs
          ((integrable_const 1).add ht.1.integrable_sq)
          (fun x => by have hsq := sq_nonneg (|F t x| - 1); nlinarith [sq_abs (F t x)])
      _ = 1 + ∫ x, F t x ^ 2 ∂μ t := by
        rw [integral_add (integrable_const 1) ht.1.integrable_sq]
        simp
      _ ≤ _ := add_le_add_right ht.2 1
  have di : Integrable (fun t => u t - m t) ν :=
    Integrable.of_bound (hu.sub hm) (B / L) (by simpa only [Real.norm_eq_abs] using err)
  have ui : Integrable u ν := (di.add mi).congr (ae_of_all _ fun t => sub_add_cancel (u t) (m t))
  calc
    _ = |∫ t, u t - m t ∂ν| := congrArg abs (integral_sub ui mi).symm
    _ ≤ ∫ t, |u t - m t| ∂ν := abs_integral_le_integral_abs
    _ ≤ ∫ _ : T, B / L ∂ν := integral_mono_ae di.abs (integrable_const _) err
    _ = _ := by rw [integral_const, smul_eq_mul]

/-- The numerical cutoff sequence exp(-(n+1))/2 recovers the whole averaged
potential at every endpoint to which the common band estimate applies. -/
theorem closedLine_band_nash_truncation_tendsto {T : Type*} [MeasurableSpace T]
    (ν : Measure T) [IsFiniteMeasure ν] {X : T → Type*} [∀ t, MeasurableSpace (X t)]
    (μ : ∀ t, Measure (X t)) [∀ t, IsProbabilityMeasure (μ t)] (F : ∀ t, X t → ℝ)
    {B : ℝ} (moments : ∀ᵐ t ∂ν, MemLp (F t) 2 (μ t) ∧ (∫ x, F t x ^ 2 ∂μ t) ≤ B) :
    let δ (n : ℕ) := Real.exp (-((n : ℝ) + 1)) / 2
    let m (t : T) := ∫ x, F t x ∂μ t
    let u (n : ℕ) (t : T) := ∫ x, positiveSourceTimeTransition (δ n) (δ n)
      (Real.exp (-F t x)) * F t x ∂μ t
    AEStronglyMeasurable m ν → (∀ n, AEStronglyMeasurable (u n) ν) →
      Tendsto (fun n => ∫ t, u n t ∂ν) atTop (𝓝 (∫ t, m t ∂ν)) := by
  intro δ m u hm hu
  apply tendsto_iff_dist_tendsto_zero.mpr
  have vanish : Tendsto (fun n : ℕ => ν.real univ * (B / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, Nat.cast_add, Nat.cast_one, mul_zero] using
      (((tendsto_const_div_atTop_nhds_zero_nat B).comp (tendsto_add_atTop_nat 1)).const_mul
        (ν.real univ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds vanish (fun _ => dist_nonneg)
  intro n
  change dist (∫ t, u n t ∂ν) (∫ t, m t ∂ν) ≤ _
  rw [Real.dist_eq]
  exact closedLine_band_nash_truncation_error ν μ F moments (by positivity : 0 < (n : ℝ) + 1)
    (half_pos (Real.exp_pos _)) (by dsimp only [δ]; linarith) hm (hu n)

end RicciFlow.VolumeDichotomy
