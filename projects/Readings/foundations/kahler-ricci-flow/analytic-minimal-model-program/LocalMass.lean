/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A comparison inequality for measures of fixed total mass

The locality used here concerns open sets only. A small translation
separates the two regions of agreement. The measure of the intervening
contact set need not vanish.
-/

open Set

namespace MeasureTheory

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- A local assignment of measures of the same finite mass on a class of
continuous potentials closed under translations and maxima. -/
structure IsLocalFixedMass (P : Set (X → ℝ)) (m : (X → ℝ) → Measure X) : Prop where
  continuous : ∀ u ∈ P, Continuous u
  finite : ∀ u ∈ P, m u univ ≠ ⊤
  mass : ∀ u ∈ P, ∀ v ∈ P, m u univ = m v univ
  locality : ∀ u ∈ P, ∀ v ∈ P, ∀ U, IsOpen U → EqOn u v U → m u U = m v U
  translate : ∀ u ∈ P, ∀ a : ℝ, (fun x => u x + a) ∈ P ∧ m (fun x => u x + a) = m u
  maximum : ∀ u ∈ P, ∀ v ∈ P, (fun x => max (u x) (v x)) ∈ P

namespace IsLocalFixedMass

variable [OpensMeasurableSpace X] {P : Set (X → ℝ)} {m : (X → ℝ) → Measure X}
  {u v : X → ℝ}

/-- On the open set where the first potential is larger, its measure
has smaller or equal mass. No assumption on the levels of u − v is needed. -/
theorem measure_lt_le (hm : IsLocalFixedMass P m) (hu : u ∈ P) (hv : v ∈ P) :
    m u {x | v x < u x} ≤ m v {x | v x < u x} := by
  let A := {x | v x < u x}
  have cv := hm.continuous v hv
  have cu := hm.continuous u hu
  have ha : MeasurableSet A := (isOpen_lt cv cu).measurableSet
  have inner (e : ℝ) (he : 0 < e) : m u {x | v x + e < u x} ≤ m v A := by
    let w := fun x => v x + e
    let f := fun x => max (u x) (w x)
    let U := {x | w x < u x}
    let V := {x | u x < w x}
    obtain ⟨hw, eq⟩ := hm.translate v hv e
    have hf := hm.maximum u hu w hw
    have cw := hm.continuous w hw
    have ov : IsOpen V := isOpen_lt cu cw
    have dj : Disjoint U V := by
      apply disjoint_left.mpr
      intro x h k
      exact (show w x < u x from h).not_ge (show u x < w x from k).le
    have sub : Aᶜ ⊆ V := by
      intro x hx
      change ¬v x < u x at hx
      exact lt_of_le_of_lt (not_lt.mp hx) (lt_add_of_pos_right _ he)
    have first : m u U = m f U :=
      hm.locality u hu f hf U (isOpen_lt cw cu) fun x hx => (max_eq_left hx.le).symm
    have last : m v V = m f V := by
      rw [← eq]
      exact hm.locality w hw f hf V ov fun x hx => (max_eq_right hx.le).symm
    have fin : m v Aᶜ ≠ ⊤ :=
      ne_top_of_le_ne_top (hm.finite v hv) (measure_mono (subset_univ _))
    apply ENNReal.le_of_add_le_add_right fin
    calc
      m u U + m v Aᶜ ≤ m u U + m v V := add_le_add_right (measure_mono sub) _
      _ = m f (U ∪ V) := by rw [first, last, measure_union dj ov.measurableSet]
      _ ≤ m f univ := measure_mono (subset_univ _)
      _ = m v A + m v Aᶜ := by rw [measure_add_measure_compl ha, hm.mass f hf v hv]
  let S (n : ℕ) := {x | v x + 1 / ((n : ℝ) + 1) < u x}
  have mono : Monotone S := by
    intro n k h x hx
    have le : (n : ℝ) ≤ k := by exact_mod_cast h
    exact lt_of_le_of_lt (add_le_add_right
      (one_div_le_one_div_of_le (by positivity) (by linarith : (n : ℝ) + 1 ≤ k + 1)) _) hx
  have sub : A ⊆ ⋃ n, S n := by
    intro x hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr (show v x < u x from hx))
    exact mem_iUnion.mpr ⟨n, by change v x + _ < u x; linarith⟩
  refine (measure_mono (μ := m u) sub).trans ?_
  rw [mono.measure_iUnion]
  exact iSup_le fun n => inner _ (by positivity)

end IsLocalFixedMass

end MeasureTheory
