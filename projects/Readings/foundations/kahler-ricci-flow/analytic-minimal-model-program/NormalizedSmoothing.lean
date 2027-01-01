/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.KltSmoothing
import RicciFlow.Analysis.Elliptic.DensityMassLimit
import Mathlib.Topology.Order.LiminfLimsup

/-! # Normalizing the prescribed densities on the resolution -/

open Filter Set Real
open scoped Topology

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {V : Measure X} [IsFiniteMeasure V]
  {g : X → ℝ} {f : ℕ → X → ℝ}

/-- The limiting total mass is strictly positive. In particular this
is not an inference from the positivity of each integral alone. -/
theorem HasKltSmoothing.total (data : HasKltSmoothing V f g) (nonzero : V ≠ 0)
    (pos : ∀ j, ∀ᵐ x ∂V, 0 < f j x) :
    0 < ∫ x, g x ∂V := by
  obtain ⟨p, hp, G, iG, dom⟩ := data.envelope
  obtain ⟨B, iB, hb⟩ := entropy_envelope hp iG pos dom 0
  simp only [pow_zero, mul_one] at hb
  have ig : Integrable g V := by
    refine iB.mono' data.2.1.aestronglyMeasurable ?_
    filter_upwards [data.convergence, ae_all_iff.mpr hb] with x hx h
    exact le_of_tendsto hx.2.norm (Eventually.of_forall h)
  rw [integral_pos_iff_support_of_nonneg_ae (data.convergence.mono fun _ h => h.1.le) ig]
  refine (Measure.measure_univ_pos.mpr nonzero).trans_le (measure_mono_ae ?_)
  filter_upwards [data.convergence] with x hx
  exact fun _ => hx.1.ne'

/-- The same log bound holds for every index, and multiplying the
density by the normalizer preserves a uniform power moment. -/
theorem HasKltSmoothing.normalized (data : HasKltSmoothing V f g) (nonzero : V ≠ 0)
    (pos : ∀ j x, 0 < f j x) {D : ℕ → ℝ} {d : ℝ}
    (vol : Tendsto D atTop (𝓝 d)) (hd : 0 < d)
    {c : ℕ → ℝ} (hc : ∀ j, 0 < c j) (ratio : ∀ j, c j = D j / ∫ x, f j x ∂V) :
    ∃ R ε L : ℝ, 0 < ε ∧ ∀ j, |log (c j)| ≤ R ∧
      (∫ x, (c j * f j x) ^ (1 + ε) ∂V) ≤ L := by
  have hf := fun j => Eventually.of_forall (f := ae V) (pos j)
  obtain ⟨p, hp, G, iG, dom⟩ := data.envelope
  have mass := data.total nonzero hf
  have lim : Tendsto c atTop (𝓝 (d / ∫ x, g x ∂V)) := by
    rw [funext ratio]
    exact (resolution_normalizer hp iG data.1 hf dom
      (data.convergence.mono fun _ h => h.2) mass vol hd).1
  obtain ⟨R, hR⟩ := (lim.log (div_pos hd mass).ne').abs.bddAbove_range
  obtain ⟨M, hM⟩ := lim.bddAbove_range
  refine ⟨R, p - 1, ∫ x, M ^ p * G x ∂V, sub_pos.mpr hp, fun j =>
    ⟨hR (mem_range_self j), ?_⟩⟩
  rw [show 1 + (p - 1) = p by ring]
  have bound : ∀ᵐ x ∂V, ‖(c j * f j x) ^ p‖ ≤ M ^ p * G x := by
    filter_upwards [dom j] with x hx
    rw [Real.norm_of_nonneg (rpow_nonneg (mul_pos (hc j) (pos j x)).le _),
      mul_rpow (hc j).le (pos j x).le]
    have hj := hM (mem_range_self j)
    exact mul_le_mul (rpow_le_rpow (hc j).le hj (zero_lt_one.trans hp).le)
      ((le_abs_self _).trans hx) (rpow_nonneg (pos j x).le _) (rpow_nonneg ((hc j).le.trans hj) _)
  have major := iG.const_mul (M ^ p)
  exact integral_mono_ae (major.mono'
    ((measurable_const.mul (data.1 j)).pow_const p).aestronglyMeasurable bound)
    major (bound.mono fun _ h => (le_abs_self _).trans h)

end MeasureTheory
