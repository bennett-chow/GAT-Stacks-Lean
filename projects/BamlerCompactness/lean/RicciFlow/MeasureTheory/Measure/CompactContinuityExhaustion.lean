/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Measure.CompactContinuitySet
import Mathlib.Analysis.SpecificLimits.Basic
/-! # Conull compact continuity exhaustion retaining countably many prescribed times -/
open Set Filter MeasureTheory TopologicalSpace
open scoped ENNReal Topology
namespace MeasureTheory
/-- A finite-volume measurable real set and a function with countably many
relative discontinuities have increasing compact continuity sets retaining
any prescribed finite sets at each stage, with complement volumes tending to
zero and conull union. Exact coverage of every time is not asserted. -/
theorem exists_monotone_compact_continuity_conull
    {I : Set ℝ} (hI : MeasurableSet I) (hfin : volume I ≠ ∞)
    (f : I → ℝ) (hf : {t | ¬ ContinuousAt f t}.Countable)
    (J : ℕ → Set ℝ) (hJ : ∀ n, (J n).Finite) (hJI : ∀ n, J n ⊆ I) :
    ∃ K : ℕ → Set ℝ, Monotone K ∧
      (∀ n, IsCompact (K n) ∧ K n ⊆ I ∧ J n ⊆ K n ∧
        ContinuousOn f {t | (t : ℝ) ∈ K n}) ∧
      Tendsto (fun n => volume (I \ K n)) atTop (𝓝 0) ∧
      volume (I \ ⋃ n, K n) = 0 ∧ (⋃ n, J n) ⊆ ⋃ n, K n := by
  have he (n : ℕ) : 0 < (1 / 2 : ℝ) ^ n := pow_pos (by norm_num) _
  have hex (n : ℕ) := exists_compact_continuity_superset_finite hI hfin
    (hJ n) (hJI n) f hf (ENNReal.ofReal_pos.mpr (he n)).ne'
  choose C hCc hCI hJC hCf hCv using hex
  let K : ℕ → Set ℝ := Nat.rec (C 0) (fun n L => L ∪ C (n + 1))
  have hmono : Monotone K := monotone_nat_of_le_succ fun n => subset_union_left
  have hCK (n : ℕ) : C n ⊆ K n := by
    cases n with
    | zero => exact subset_rfl
    | succ n => exact subset_union_right
  have hK (n : ℕ) : IsCompact (K n) ∧ K n ⊆ I ∧
      ContinuousOn f {t | (t : ℝ) ∈ K n} := by
    induction n with
    | zero => exact ⟨hCc 0,hCI 0,hCf 0⟩
    | succ n ih =>
      exact ⟨ih.1.union (hCc _),union_subset ih.2.1 (hCI _),
        ih.2.2.union_of_isClosed (hCf _)
          (ih.1.isClosed.preimage continuous_subtype_val)
          ((hCc _).isClosed.preimage continuous_subtype_val)⟩
  have hsmall (n : ℕ) : volume (I \ K n) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n) :=
    (measure_mono (sdiff_subset_sdiff_right (hCK n))).trans (hCv n).le
  have hpow : Tendsto (fun n : ℕ => ENNReal.ofReal ((1 / 2 : ℝ) ^ n)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
        (by norm_num : (1/2 : ℝ) < 1))
  have hzero : Tendsto (fun n => volume (I \ K n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
      (fun _ => bot_le) hsmall
  refine ⟨K,hmono,fun n => ⟨(hK n).1,(hK n).2.1,(hJC n).trans (hCK n),(hK n).2.2⟩,
    hzero,?_,?_⟩
  · apply le_antisymm _ bot_le
    exact ge_of_tendsto hzero (Eventually.of_forall fun n =>
      measure_mono (sdiff_subset_sdiff_right (subset_iUnion K n)))
  · exact iUnion_mono fun n => (hJC n).trans (hCK n)
end MeasureTheory

namespace MeasureTheory
/-- The conull union of increasing compact continuity sets can contain ANY
prescribed countable subset, including all discontinuities. No sigma-compactness
of the entire continuity set is assumed. -/
theorem exists_compact_continuity_conull_containing_countable
    {I J : Set ℝ} (hI : MeasurableSet I) (hfin : volume I ≠ ∞)
    (f : I → ℝ) (hf : {t | ¬ ContinuousAt f t}.Countable)
    (hJ : J.Countable) (hJI : J ⊆ I) :
    ∃ K : ℕ → Set ℝ, Monotone K ∧
      (∀ n, IsCompact (K n) ∧ K n ⊆ I ∧ ContinuousOn f {t | (t : ℝ) ∈ K n}) ∧
      Tendsto (fun n => volume (I \ K n)) atTop (𝓝 0) ∧
      volume (I \ ⋃ n, K n) = 0 ∧ J ⊆ ⋃ n, K n := by
  classical
  obtain ⟨s,hs⟩ := countable_iff_exists_subset_range.mp hJ
  let L (n : ℕ) : Set ℝ := J ∩ {s n}
  have hL (n : ℕ) : (L n).Finite := (finite_singleton _).subset inter_subset_right
  obtain ⟨K,hmono,hK,hvol,hnull,hLK⟩ := exists_monotone_compact_continuity_conull
    hI hfin f hf L hL (fun _ => inter_subset_left.trans hJI)
  refine ⟨K,hmono,fun n => ⟨(hK n).1,(hK n).2.1,(hK n).2.2.2⟩,hvol,hnull,?_⟩
  intro t ht
  obtain ⟨n,rfl⟩ := hs ht
  exact hLK (mem_iUnion.mpr ⟨n,ht,rfl⟩)
end MeasureTheory
