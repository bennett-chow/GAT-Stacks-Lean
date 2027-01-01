/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic

/-! Relative-mass control for another measure, including singular measures. -/
noncomputable section
open Set Filter
open scoped ENNReal Topology
namespace MeasureTheory
variable {X : Type*} [MeasurableSpace X]

/-- Restricting an arbitrary measure to a smaller set costs only the relative
mass of the reference measure. No absolute continuity or density is required. -/
theorem measureReal_div_le_mul_of_subset_of_mass_le
    (ν μ : Measure X) {A B : Set X} (hAB : A ⊆ B)
    (hμA : μ A ≠ 0) (hμB : μ B ≠ ∞) (hνB : ν B ≠ ∞)
    {D : ℝ} (hmass : μ B ≤ ENNReal.ofReal D * μ A) :
    ν.real A / μ.real A ≤ D * (ν.real B / μ.real B) := by
  have hAfin : μ A ≠ ∞ := ne_top_of_le_ne_top hμB (measure_mono hAB)
  have hBpos : μ B ≠ 0 := ne_of_gt
    (lt_of_lt_of_le (pos_iff_ne_zero.mpr hμA) (measure_mono hAB))
  have hD : 0 < D := by
    by_contra hn
    have hz : ENNReal.ofReal D = 0 := ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hn)
    rw [hz, zero_mul] at hmass
    exact hBpos (le_antisymm hmass bot_le)
  have hAp : 0 < μ.real A := ENNReal.toReal_pos hμA hAfin
  have hBp : 0 < μ.real B := ENNReal.toReal_pos hBpos hμB
  have hratio : μ.real B / μ.real A ≤ D := by
    apply (div_le_iff₀ hAp).mpr
    have hh := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hAfin) hmass
    simpa only [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal hD.le] using hh
  calc
    ν.real A / μ.real A ≤ ν.real B / μ.real A :=
      div_le_div_of_nonneg_right (ENNReal.toReal_mono hνB (measure_mono hAB)) hAp.le
    _ = (μ.real B / μ.real A) * (ν.real B / μ.real B) := by
      field_simp [hAp.ne', hBp.ne']
    _ ≤ D * (ν.real B / μ.real B) :=
      mul_le_mul_of_nonneg_right hratio (div_nonneg measureReal_nonneg hBp.le)

/-- A vanishing normalized mass restricts along nested sets with a uniform
relative reference-mass bound, even on varying measure spaces. Only eventual
finiteness and positive reference mass are needed. -/
theorem tendsto_measureReal_div_zero_of_larger_set
    {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    (ν μ : ∀ i, Measure (X i)) (A B : ∀ i, Set (X i)) (D : ℝ)
    (hgeom : ∀ᶠ i in atTop, A i ⊆ B i ∧ μ i (A i) ≠ 0 ∧ μ i (B i) ≠ ∞ ∧
      ν i (B i) ≠ ∞ ∧ μ i (B i) ≤ ENNReal.ofReal D * μ i (A i))
    (hlim : Tendsto (fun i => (ν i).real (B i) / (μ i).real (B i)) atTop (𝓝 0)) :
    Tendsto (fun i => (ν i).real (A i) / (μ i).real (A i)) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun _ =>
    div_nonneg measureReal_nonneg measureReal_nonneg) ?_
    (by simpa only [mul_zero] using hlim.const_mul D)
  filter_upwards [hgeom] with i hi
  exact measureReal_div_le_mul_of_subset_of_mass_le (ν i) (μ i)
    hi.1 hi.2.1 hi.2.2.1 hi.2.2.2.1 hi.2.2.2.2
end MeasureTheory
