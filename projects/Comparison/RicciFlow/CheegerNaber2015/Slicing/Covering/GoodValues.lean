/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.MeasureTheory.Measure.Real

/-!
# Good target values with fibers inside the observation domain

Remove measurable hulls of the missed target values and the image of the bad
locus. This keeps the precise volume estimates even when neither image has
already been proved measurable.
-/

open Set MeasureTheory
open scoped ENNReal

namespace MeasureTheory

/-- Almost coverage and small bad image give a measurable set of target values
whose fibers meet the chosen domain and avoid the bad set everywhere. -/
theorem exists_good_values_of_image_estimates {X Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (f : X → Y) (D A : Set X) (T : Set Y)
    (hT : MeasurableSet T) (hfin : μ T ≠ ⊤) {a b : ℝ} (hb : 0 ≤ b)
    (hmiss : μ (T \ f '' D) < ENNReal.ofReal a) (hbad : μ (f '' A) ≤ ENNReal.ofReal b) :
    ∃ G ⊆ T, MeasurableSet G ∧ μ.real T - a - b < μ.real G ∧
      (∀ y ∈ G, ∃ x ∈ D, f x = y) ∧ ∀ x, f x ∈ G → x ∉ A := by
  let P := toMeasurable μ (T \ f '' D)
  let Q := toMeasurable μ (f '' A)
  let G := T \ (P ∪ Q)
  have hP : μ P = μ (T \ f '' D) := measure_toMeasurable _
  have hQ : μ Q = μ (f '' A) := measure_toMeasurable _
  have hGT : G ⊆ T := sdiff_subset
  have hGfin := (measure_mono hGT).trans_lt hfin.lt_top
  have hpfin := hmiss.trans_le (le_top : ENNReal.ofReal a ≤ ⊤)
  have hqfin := hbad.trans_lt ENNReal.ofReal_lt_top
  have hcover : T ⊆ G ∪ (P ∪ Q) := by
    intro y hy
    by_cases h : y ∈ P ∪ Q
    · exact Or.inr h
    · exact Or.inl ⟨hy, h⟩
  have hmass : μ T ≤ μ G + (μ (T \ f '' D) + μ (f '' A)) := by
    calc
      μ T ≤ μ (G ∪ (P ∪ Q)) := measure_mono hcover
      _ ≤ μ G + μ (P ∪ Q) := measure_union_le _ _
      _ ≤ μ G + (μ P + μ Q) := add_le_add_right (measure_union_le _ _) _
      _ = _ := by rw [hP, hQ]
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨hGfin.ne, ENNReal.add_ne_top.mpr ⟨hpfin.ne, hqfin.ne⟩⟩) hmass
  rw [ENNReal.toReal_add hGfin.ne (ENNReal.add_ne_top.mpr ⟨hpfin.ne, hqfin.ne⟩),
    ENNReal.toReal_add hpfin.ne hqfin.ne] at hreal
  have ha := (ENNReal.ofReal_pos.mp (zero_le.trans_lt hmiss)).le
  have hmr := (ENNReal.toReal_lt_toReal hpfin.ne ENNReal.ofReal_ne_top).2 hmiss
  have hbr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad
  rw [ENNReal.toReal_ofReal ha] at hmr
  rw [ENNReal.toReal_ofReal hb] at hbr
  refine ⟨G, hGT, hT.diff ((measurableSet_toMeasurable ..).union (measurableSet_toMeasurable ..)),
    ?_, ?_, ?_⟩
  · change (μ T).toReal - a - b < (μ G).toReal
    linarith
  · intro y hy
    by_contra hno
    exact hy.2 (Or.inl (subset_toMeasurable μ _ ⟨hy.1, hno⟩))
  · intro x hx hA
    exact hx.2 (Or.inr (subset_toMeasurable μ _ ⟨x, hA, rfl⟩))

end MeasureTheory
