/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.DisjointCompactCores
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! # Compact chart cores with uniformly small comparison-potential oscillation -/
noncomputable section
open Set Filter Function MeasureTheory
open scoped ENNReal NNReal
namespace MeasureTheory.Measure
variable {X ι : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [Countable ι]

/-- Almost all mass in a Borel window is captured by disjoint compact pieces
lying in single members of the given cover and in strips of width δ in potential. -/
theorem exists_disjoint_compact_potential_cores (μ : Measure X) [IsFiniteMeasure μ]
    [InnerRegularCompactLTTop μ] (U : ι → Set X) (hU : ∀ i, MeasurableSet (U i))
    (hfull : ∀ᵐ x ∂μ, x ∈ ⋃ i, U i) {W : Set X} (hW : MeasurableSet W)
    (h : X → ℝ) (hm : Measurable h) {δ : ℝ} (hδ : 0 < δ) (q : ℝ≥0)
    (hq : (q : ℝ≥0∞) < μ W) :
    ∃ (I : Finset ℕ) (j : ℕ → ι) (K : ℕ → Set X) (w : ℕ → ℝ),
      (∀ n, IsCompact (K n) ∧ K n ⊆ U (j n) ∧ K n ⊆ W ∧
        ∀ x ∈ K n, w n ≤ h x ∧ h x ≤ w n + δ) ∧ Pairwise (Disjoint on K) ∧
        (q : ℝ) < ∑ n ∈ I, μ.real (K n) := by
  classical
  let V (k : ι × ℤ) := (U k.1 ∩ W) ∩ h ⁻¹' Ico ((k.2 : ℝ)*δ) ((k.2 : ℝ)*δ+δ)
  have hV (k : ι × ℤ) : MeasurableSet (V k) := ((hU _).inter hW).inter (hm measurableSet_Ico)
  have he : μ (⋃ k, V k) = μ W := by
    apply measure_congr
    filter_upwards [hfull] with x hx
    apply propext
    constructor
    · intro hVx
      obtain ⟨k,hk⟩ := mem_iUnion.mp hVx
      exact hk.1.2
    · intro hw
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      let z : ℤ := ⌊h x / δ⌋
      have hz : (z : ℝ) ≤ h x / δ := Int.floor_le _
      have hz' : h x / δ < (z : ℝ) + 1 := Int.lt_floor_add_one _
      exact mem_iUnion.mpr ⟨(i,z),⟨hi,hw⟩,(le_div_iff₀ hδ).mp hz,by
        simpa only [add_mul,one_mul] using (div_lt_iff₀ hδ).mp hz'⟩
  obtain ⟨I,j,K,hK,hd,hq'⟩ := μ.exists_disjoint_compact_cores V hV q (he ▸ hq)
  exact ⟨I,fun n => (j n).1,K,fun n => ((j n).2 : ℝ)*δ,fun n =>
    ⟨(hK n).1,fun _ hx => ((hK n).2 hx).1.1,fun _ hx => ((hK n).2 hx).1.2,
      fun _ hx => ⟨((hK n).2 hx).2.1,((hK n).2 hx).2.2.le⟩⟩,hd,hq'⟩

end MeasureTheory.Measure
