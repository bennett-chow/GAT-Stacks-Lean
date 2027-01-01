/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.MeasureTheory.Measure.MixingMass
import RicciFlow.MeasureTheory.Measure.SeparatingPotentials
import Mathlib.MeasureTheory.Measure.Regular

/-! # Weak lower semicontinuity on open sets by mixed comparison -/

open Set Filter
open scoped ENNReal Topology

namespace MeasureTheory.IsLocalFixedMass

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {P : Set (X → ℝ)} {m : (X → ℝ) → Measure X} {d : ℕ} {K G : Set X}
  {u : X → ℝ} {v : ℕ → X → ℝ}

/-- First work on a fixed compact subset of the open set. The two
perturbing potentials are independent of the sequence index. -/
theorem compact_le_liminf [T2Space X] (h : IsLocalFixedMass P m)
    (mix : HasMixingMass P m d) (sep : HasSeparatingPotentials P)
    (hu : u ∈ P) (hv : ∀ n, v n ∈ P) (lim : TendstoUniformly v u atTop)
    (hk : IsCompact K) (hg : IsOpen G) (sub : K ⊆ G) :
    m u K ≤ liminf (fun n => m (v n) G) atTop := by
  obtain ⟨a, ha, b, hb, r, hr, hi, ho⟩ := sep K G hk hg sub
  have : IsFiniteMeasure (m u) := ⟨lt_top_iff_ne_top.mpr (h.finite u hu)⟩
  refine (le_liminf_iff).2 ?_
  intro B hB
  have fin : B ≠ ∞ := ne_top_of_lt hB
  have lt : B.toReal < (m u).real K :=
    (ENNReal.toReal_lt_toReal fin (measure_ne_top _ _)).mpr hB
  obtain ⟨t, ht, one, strict⟩ := exists_mixing_weight (M := (m u).real univ) lt d
  filter_upwards [eventually_mixed_crossing lim hr ht one hi ho] with n hn
  have : IsFiniteMeasure (m (v n)) := ⟨lt_top_iff_ne_top.mpr (h.finite _ (hv n))⟩
  have est := h.mixed_budget mix hu (hv n) ha hb ht.le one.le
    hk.measurableSet hg.measurableSet hn.1 hn.2
  have total : (m (v n)).real univ = (m u).real univ :=
    congrArg ENNReal.toReal (h.mass _ (hv n) _ hu)
  have sum := measureReal_add_measureReal_compl (μ := m (v n)) hg.measurableSet
  rw [total] at sum
  apply (ENNReal.toReal_lt_toReal fin (measure_ne_top _ _)).mp
  by_contra! le
  have cost : (m u).real univ - B.toReal ≤ (m (v n)).real Gᶜ := by
    change (m (v n)).real G ≤ B.toReal at le
    linarith
  exact strict.not_ge ((mul_le_mul_of_nonneg_left (add_le_add_right cost _)
    (pow_nonneg (sub_nonneg.mpr one.le) d)).trans est)

/-- Taking the supremum over compact subsets of G is safe after the
limit inferior. No estimate uniform over choices of compact set is used. -/
theorem open_le_liminf [T2Space X] (h : IsLocalFixedMass P m)
    (mix : HasMixingMass P m d) (sep : HasSeparatingPotentials P)
    (hu : u ∈ P) (hv : ∀ n, v n ∈ P) (lim : TendstoUniformly v u atTop)
    [Measure.Regular (m u)] (G : Set X) (hg : IsOpen G) :
    m u G ≤ liminf (fun n => m (v n) G) atTop := by
  rw [hg.measure_eq_iSup_isCompact (m u)]
  exact iSup_le fun _ => iSup_le fun sub => iSup_le fun hk =>
    h.compact_le_liminf mix sep hu hv lim hk hg sub

end MeasureTheory.IsLocalFixedMass
