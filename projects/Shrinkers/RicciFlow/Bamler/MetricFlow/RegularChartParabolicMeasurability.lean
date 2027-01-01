/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ParabolicTopology
import RicciFlow.Bamler.MetricFlow.ParabolicNeighborhoodSlice
import RicciFlow.Bamler.MetricFlow.RegularChartMeasure
/-! # Joint Borel measurability of actual parabolic neighborhoods in regular charts -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf
attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelSpace_borelOf

/-- The full Pstar set, including both time faces, has a Borel preimage in every regular chart. -/
theorem RegularChart.measurableSet_preimage_parabolicNeighborhood
    {I : Set ℝ} {F : MetricFlow.{u} I} (φ : F.RegularChart)
    (q : F.SpaceTime) (A m p : ℝ≥0) (hb : (q.time : ℝ) - m ∈ I) :
    MeasurableSet (φ.toSpaceTime ⁻¹' F.parabolicNeighborhood q A m p hb) := by
  classical
  let b : ℝ := (q.time : ℝ) - m
  let s : I := ⟨b, hb⟩
  let μ := F.kernelProbability s q.time (sub_le_self _ m.coe_nonneg) q.point
  let V : Set (φ.Carrier × φ.times) := φ.toSpaceTime ⁻¹'
    F.parabolicNeighborhood q A m p hb
  let U : Set (φ.Carrier × φ.times) :=
    (φ.toSpaceTime ⁻¹' F.pastKernelBall s μ A) ∩
      {z | (z.2 : ℝ) ≤ (q.time : ℝ) + p}
  have hU : MeasurableSet U :=
    ((F.isOpen_pastKernelBall s μ A).preimage
      φ.isOpenEmbedding_toSpaceTime.continuous).measurableSet.inter
      (isClosed_Iic.preimage (continuous_subtype_val.comp continuous_snd)).measurableSet
  have hUV : U ⊆ V := by
    rintro z ⟨⟨hlt, hc⟩, hu⟩
    exact ⟨hlt.le, hu, hc⟩
  by_cases hs : b ∈ φ.times
  · let S : Set φ.Carrier := {x |
      φ.toSpaceTime (x, ⟨b, hs⟩) ∈ F.parabolicNeighborhood q A m p hb}
    have hS : IsOpen S :=
      (F.isOpen_parabolicNeighborhood_slice q A m p hb
        ⟨b, φ.times_subset hs⟩).preimage (φ.continuous_slice ⟨b, hs⟩)
    let B : Set (φ.Carrier × φ.times) := {z | (z.2 : ℝ) = b} ∩ Prod.fst ⁻¹' S
    have hB : MeasurableSet B :=
      (isClosed_eq (continuous_subtype_val.comp continuous_snd)
        continuous_const).measurableSet.inter
        (hS.preimage continuous_fst).measurableSet
    have heq : V = U ∪ B := by
      ext z
      constructor
      · intro hz
        obtain ⟨hl, hu, hc⟩ := hz
        rcases lt_or_eq_of_le hl with hlt | he
        · exact Or.inl ⟨⟨hlt, hc⟩, hu⟩
        · have hztime : z.2 = (⟨b, hs⟩ : φ.times) :=
            Subtype.ext (congrArg Subtype.val he).symm
          refine Or.inr ⟨congrArg Subtype.val hztime, ?_⟩
          change φ.toSpaceTime (z.1, ⟨b, hs⟩) ∈ F.parabolicNeighborhood q A m p hb
          rw [← hztime]
          exact ⟨hl, hu, hc⟩
      · rintro (hz | ⟨ht, hz⟩)
        · exact hUV hz
        · have hztime : z.2 = (⟨b, hs⟩ : φ.times) := Subtype.ext ht
          change φ.toSpaceTime (z.1, ⟨b, hs⟩) ∈ F.parabolicNeighborhood q A m p hb at hz
          rw [← hztime] at hz
          exact hz
    change MeasurableSet V
    rw [heq]
    exact hU.union hB
  · have heq : V = U := by
      apply Subset.antisymm ?_ hUV
      intro z hz
      obtain ⟨hl, hu, hc⟩ := hz
      have hne : s ≠ (φ.toSpaceTime z).time := by
        intro he
        apply hs
        have hbz : b = (z.2 : ℝ) := congrArg Subtype.val he
        simpa only [hbz] using z.2.property
      exact ⟨⟨lt_of_le_of_ne hl hne, hc⟩, hu⟩
    change MeasurableSet V
    rw [heq]
    exact hU

end Bamler.MetricFlow
