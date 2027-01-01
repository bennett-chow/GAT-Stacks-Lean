/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Analysis.SpecificLimits.Basic

/-! Increasing closed approximation of measurable sets of finite measure. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology

/-- A measurable set of finite measure for a weakly regular measure has an
increasing closed exhaustion up to a null set, with each closed set inside it. -/
theorem MeasurableSet.exists_monotone_isClosed_ae_cover
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [μ.WeaklyRegular] {s : Set X}
    (hs : MeasurableSet s) (hμ : μ s ≠ ⊤) :
    ∃ K : ℕ → Set X, (∀ n, IsClosed (K n)) ∧ Monotone K ∧
      (∀ n, K n ⊆ s) ∧ (∀ᵐ x ∂μ, x ∈ s ↔ x ∈ ⋃ n, K n) := by
  have hex (n : ℕ) := hs.exists_isClosed_sdiff_lt hμ
    (ne_of_gt (ENNReal.ofReal_pos.mpr
      (by positivity : 0 < 1 / ((n : ℝ) + 1))))
  choose F hFs hFc hFμ using hex
  let K (n : ℕ) : Set X := ⋃ i ∈ Finset.range (n + 1), F i
  have hKc (n : ℕ) : IsClosed (K n) := isClosed_biUnion_finset fun i _ => hFc i
  have hKm : Monotone K := by
    intro n m hnm
    exact biUnion_mono (Finset.range_mono (Nat.add_le_add_right hnm 1)) fun _ _ => Subset.rfl
  have hKs (n : ℕ) : K n ⊆ s := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    exact hFs i hxi
  have hFK (n : ℕ) : F n ⊆ ⋃ i, K i := by
    intro x hx
    exact mem_iUnion.mpr ⟨n, mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), hx⟩⟩
  have hzero : μ (s \ ⋃ n, K n) = 0 := by
    apply le_antisymm _ bot_le
    have ht : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero, Function.comp_def] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    apply ge_of_tendsto ht
    exact Eventually.of_forall fun n => (measure_mono (sdiff_subset_sdiff_right (hFK n))).trans
      (hFμ n).le
  refine ⟨K, hKc, hKm, hKs, ?_⟩
  have hae : ∀ᵐ x ∂μ, x ∉ s \ ⋃ n, K n := by
    rw [ae_iff]
    simp only [not_not]
    change μ (s \ ⋃ n, K n) = 0
    exact hzero
  filter_upwards [hae] with x hx
  constructor
  · intro hxs
    exact not_not.mp fun hn => hx ⟨hxs, hn⟩
  · intro hxK
    obtain ⟨n, hn⟩ := mem_iUnion.mp hxK
    exact hKs n hn
