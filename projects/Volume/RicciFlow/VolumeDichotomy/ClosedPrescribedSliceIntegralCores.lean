/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedPrescribedSliceCompactCores
import Mathlib.Analysis.SpecificLimits.Basic

/-! # One sequence of prescribed compact pieces for every integrable slice test -/
noncomputable section
open Set Filter MeasureTheory Topology
open scoped Topology ENNReal
namespace RicciFlow.VolumeDichotomy

/-- If the prescribed chart images carry full probability, one sequence of
finite disjoint compact families exhausts the measure and the integrals
of all integrable tests. The choice precedes the choice of the test. -/
theorem exists_prescribed_slice_integral_cores
    {X : Type*} [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {ι : Type*} {Y : ι → Type*} [∀ j, TopologicalSpace (Y j)]
    (f : ∀ j, Y j → X) (hf : ∀ j, IsOpenEmbedding (f j))
    (cover : μ (⋃ j, range (f j)) = 1) :
    ∃ (n : ℕ → ℕ) (j : ∀ k, Fin (n k) → ι) (K : ∀ k i, Set (Y (j k i))),
      (∀ k i, IsCompact (K k i)) ∧
      (∀ k, Pairwise fun i l => Disjoint (f (j k i) '' K k i) (f (j k l) '' K k l)) ∧
      Tendsto (fun k => ∑ i, μ.real (f (j k i) '' K k i)) atTop (𝓝 1) ∧
      ∀ F : X → ℝ, Integrable F μ →
        Tendsto (fun k => ∑ i, ∫ x in f (j k i) '' K k i, F x ∂μ) atTop (𝓝 (∫ x, F x ∂μ)) := by
  classical
  let q (k : ℕ) : ℝ := 1 - 1 / ((k : ℝ) + 1)
  have hq (k : ℕ) : q k < 1 := sub_lt_self _ (by positivity)
  have hq0 (k : ℕ) : 0 ≤ q k := sub_nonneg.mpr
    ((div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k]))
  have can (k : ℕ) : ENNReal.ofReal (q k) < μ (⋃ j, range (f j)) := by
    rw [cover, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (hq k)
  choose n j K hc hd hm using fun k =>
    exists_prescribed_disjoint_compact_slice_pieces μ f hf (can k)
  let C (k : ℕ) (i : Fin (n k)) := f (j k i) '' K k i
  let B (k : ℕ) := ⋃ i, C k i
  have mC (k : ℕ) (i : Fin (n k)) : MeasurableSet (C k i) :=
    ((hc k i).image (hf (j k i)).continuous).measurableSet
  have mB (k : ℕ) : MeasurableSet (B k) := MeasurableSet.iUnion (mC k)
  have qlim : Tendsto q atTop (𝓝 1) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
  have mass : Tendsto (fun k => μ.real (B k)) atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le qlim tendsto_const_nhds
    · intro k
      have v := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top μ _)).mpr (hm k)
      change q k ≤ (μ (⋃ i, f (j k i) '' K k i)).toReal
      simpa only [ENNReal.toReal_ofReal (hq0 k)] using v.le
    · intro k
      exact (measureReal_mono (subset_univ (B k))).trans_eq probReal_univ
  have complement : Tendsto (fun k => μ (B k)ᶜ) atTop (𝓝 0) := by
    apply (ENNReal.tendsto_toReal_zero_iff (fun _ => measure_ne_top μ _)).mp
    change Tendsto (fun k => μ.real (B k)ᶜ) atTop (𝓝 0)
    simpa only [probReal_compl_eq_one_sub (mB _),sub_self] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub mass
  refine ⟨n,j,K,hc,hd,?_,?_⟩
  · exact mass.congr fun k => measureReal_iUnion_fintype (hd k) (mC k)
  · intro F hF
    have van := hF.tendsto_setIntegral_nhds_zero (s := fun k => (B k)ᶜ) complement
    have trim := (tendsto_const_nhds (x := ∫ x, F x ∂μ)).sub van
    rw [sub_zero] at trim
    apply trim.congr
    intro k
    rw [← integral_add_compl (mB k) hF, add_sub_cancel_right]
    exact integral_iUnion_fintype (mC k) (hd k) (fun _ => hF.integrableOn)

end RicciFlow.VolumeDichotomy
