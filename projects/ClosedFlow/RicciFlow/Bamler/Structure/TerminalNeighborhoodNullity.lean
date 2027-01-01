/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ParabolicCoverNullity
import RicciFlow.Bamler.MetricFlow.KernelTransportFinite
import RicciFlow.Bamler.MetricFlow.MeasureZeroSubsets
import Mathlib.Data.Rat.Encodable

/-! # Countable terminal-neighborhood exhaustion for slice nullity

Rational time bands and integral spatial radii suffice, even if the time
interval has no least time. The resulting conull set works for every later
pole, by Bamler II's common measure class on each strict-past slice.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.MetricFlow
open scoped ENNReal NNReal Topology

namespace RicciFlow.Bamler.Structure
universe u

/-- Globalize local nullity on terminal P-star cylinders using a single
countable exhaustion, then pass to the common metric-flow measure class. -/
theorem exists_conull_measureZeroSubset_of_terminal_neighborhoods
    {I : Set ℝ} (F : MetricFlow.{u} I) (μ : F.ConjugateHeatFlow)
    {H : ℝ≥0} (hH : F.IsHConcentrated H) (hI : OrdConnected I)
    (hleft : ∀ t ∈ I, ∃ s ∈ I, s < t)
    {T : ℝ} (hT : IsGreatest I T) (p : F.Slice ⟨T, hT.1⟩)
    (E : Set F.SpaceTime) (hE : ∀ z ∈ E, (z.time : ℝ) < T)
    (hlocal : ∀ a b u v : ℝ, a ∈ I → a < b → b < u → u ≤ v → v < T →
      ∀ A : ℝ≥0, ∀ hb : b ∈ I,
        let Tm : ℝ≥0 := ⟨T - b, sub_nonneg.mpr ((hT.2 hb))⟩
        ∃ G : Set ℝ, MeasurableSet G ∧ volume Gᶜ = 0 ∧
          ∀ t : I, (t : ℝ) ∈ Icc u v → (t : ℝ) ∈ G →
            (μ.probability t : Measure (F.Slice t)) {y |
              (⟨t, y⟩ : F.SpaceTime) ∈ E ∩
                F.parabolicNeighborhood ⟨⟨T, hT.1⟩, p⟩ A Tm 0
                  (by change T - (T - b) ∈ I; simpa only [sub_sub_self] using hb)} = 0) :
    ∃ G : Set ℝ, MeasurableSet G ∧ volume Gᶜ = 0 ∧
      ∀ t : I, (t : ℝ) ∈ G →
        F.IsMeasureZeroSubset t {y | (⟨t, y⟩ : F.SpaceTime) ∈ E} := by
  classical
  let Valid : (ℚ × ℚ × ℚ × ℚ × ℕ) → Prop := fun q =>
    (q.1 : ℝ) ∈ I ∧ (q.1 : ℝ) < q.2.1 ∧ (q.2.1 : ℝ) < q.2.2.1 ∧
      (q.2.2.1 : ℝ) ≤ q.2.2.2.1 ∧ (q.2.2.2.1 : ℝ) < T
  let ι := {q : ℚ × ℚ × ℚ × ℚ × ℕ // Valid q}
  have hb (q : ι) : (q.val.2.1 : ℝ) ∈ I :=
    hI.out q.property.1 hT.1
      ⟨q.property.2.1.le,
        q.property.2.2.1.le.trans (q.property.2.2.2.1.trans q.property.2.2.2.2.le)⟩
  let Tm (q : ι) : ℝ≥0 :=
    ⟨T - (q.val.2.1 : ℝ), sub_nonneg.mpr (hT.2 (hb q))⟩
  let U (q : ι) : Set F.SpaceTime := {z |
    (z.time : ℝ) ∈ Icc (q.val.2.2.1 : ℝ) (q.val.2.2.2.1 : ℝ)} ∩
      F.parabolicNeighborhood ⟨⟨T, hT.1⟩, p⟩ q.val.2.2.2.2 (Tm q) 0
        (by change T - (T - (q.val.2.1 : ℝ)) ∈ I; simpa only [sub_sub_self] using hb q)
  have hcover : E ⊆ ⋃ q : ι, U q := by
    intro z hz
    have hzT := hE z hz
    obtain ⟨l, hl, hlz⟩ := hleft z.time z.time.2
    obtain ⟨a, hla, haz⟩ := exists_rat_btwn hlz
    obtain ⟨b, hab, hbz⟩ := exists_rat_btwn haz
    obtain ⟨u, hbu, huz⟩ := exists_rat_btwn hbz
    obtain ⟨v, hzv, hvT⟩ := exists_rat_btwn hzT
    have ha : (a : ℝ) ∈ I := hI.out hl hT.1 ⟨hla.le, haz.le.trans hzT.le⟩
    have hbI : (b : ℝ) ∈ I := hI.out ha hT.1 ⟨hab.le, hbz.le.trans hzT.le⟩
    let depth : ℝ≥0 := ⟨T - (b : ℝ), sub_nonneg.mpr (hT.2 hbI)⟩
    have hbase : T - (depth : ℝ) ∈ I := by
      change T - (T - (b : ℝ)) ∈ I
      simpa only [sub_sub_self] using hbI
    have hbefore : (⟨T - (depth : ℝ), hbase⟩ : I) ≤ z.time := by
      change T - (T - (b : ℝ)) ≤ (z.time : ℝ)
      simpa only [sub_sub_self] using hbz.le
    have hfinite := F.kernelProbability_wassersteinOnePrimal_ne_top hH
      ⟨T - (depth : ℝ), hbase⟩ ⟨T, hT.1⟩ z.time
      (sub_le_self _ depth.coe_nonneg) hbefore p z.point
    obtain ⟨R, hcost, _⟩ :=
      ENNReal.lt_iff_exists_nnreal_btwn.mp (lt_top_iff_ne_top.mpr hfinite)
    obtain ⟨A, hRA⟩ := exists_nat_gt (R : ℝ)
    have hRA' : (R : ℝ≥0∞) < (A : ℝ≥0∞) := by exact_mod_cast hRA
    let q : ι := ⟨(a, b, u, v, A), ha, hab, hbu, huz.le.trans hzv.le, hvT⟩
    refine mem_iUnion.mpr ⟨q, ?_⟩
    refine ⟨⟨huz.le, hzv.le⟩, hbefore, ?_, ?_⟩
    · simpa using hzT.le
    · exact hcost.trans hRA'
  have hnull (q : ι) : ∃ G : Set ℝ, MeasurableSet G ∧ volume Gᶜ = 0 ∧
      ∀ t : I, (t : ℝ) ∈ G →
        (μ.probability t : Measure (F.Slice t))
          {y | (⟨t, y⟩ : F.SpaceTime) ∈ E ∩ U q} = 0 := by
    obtain ⟨G, hG, hGc, hzero⟩ := hlocal _ _ _ _ q.property.1 q.property.2.1
      q.property.2.2.1 q.property.2.2.2.1 q.property.2.2.2.2
      q.val.2.2.2.2 (hb q)
    refine ⟨G, hG, hGc, ?_⟩
    intro t ht
    by_cases hband : (t : ℝ) ∈ Icc (q.val.2.2.1 : ℝ) (q.val.2.2.2.1 : ℝ)
    · apply measure_mono_null (t := {y | (⟨t, y⟩ : F.SpaceTime) ∈ E ∩
        F.parabolicNeighborhood ⟨⟨T, hT.1⟩, p⟩ q.val.2.2.2.2 (Tm q) 0
          (by change T - (T - (q.val.2.1 : ℝ)) ∈ I; simpa only [sub_sub_self] using hb q)})
      · exact fun y hy => ⟨hy.1, hy.2.2⟩
      · exact hzero t hband ht
    · have hempty : {y | (⟨t, y⟩ : F.SpaceTime) ∈ E ∩ U q} = ∅ := by
        ext y
        simp only [mem_ofPred_eq, mem_inter_iff, U, mem_empty_iff_false, iff_false]
        exact fun hy => hband hy.2.1
      rw [hempty, measure_empty]
  obtain ⟨G, hG, hGc, hzero⟩ :=
    exists_conull_slice_mass_zero_of_countable_cover F μ E U hcover hnull
  refine ⟨G, hG, hGc, ?_⟩
  intro t ht
  by_cases htT : (t : ℝ) < T
  · exact (μ.measure_eq_zero_iff_isMeasureZeroSubset (s := ⟨T, hT.1⟩) htT _).mp
      (hzero t ht)
  · have hempty : {y | (⟨t, y⟩ : F.SpaceTime) ∈ E} = ∅ := by
      ext y
      exact iff_false_intro fun hy => htT (hE ⟨t, y⟩ hy)
    rw [hempty]
    exact F.isMeasureZeroSubset_empty t

end RicciFlow.Bamler.Structure
