/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.KernelTransportFinite
import RicciFlow.Bamler.MetricFlow.ParabolicNeighborhood
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Countable parabolic exhaustion from the actual terminal pole -/
noncomputable section
open Set MeasureTheory MeasureTheory.ProbabilityMeasure
open scoped NNReal ENNReal
universe u
namespace Bamler.MetricFlow
variable (F : MetricFlow.{u} (Iic (0 : ℝ)))

/-- The parabolic neighborhood of the given pole at time zero, with spatial
radius and past depth given by independent natural numbers. -/
def terminalNeighborhood (p : F.Slice ⟨0, mem_Iic.mpr le_rfl⟩) (m n : ℕ) : Set F.SpaceTime :=
  F.parabolicNeighborhood ⟨⟨0, mem_Iic.mpr le_rfl⟩, p⟩ n m 0 (by
    change (0 : ℝ) - (m : ℝ≥0) ≤ 0
    simp)

/-- Every past point belongs to one of these neighborhoods. Finite transport
between the two actual backward kernels is the only spatial ingredient. -/
theorem exists_mem_terminalNeighborhood {H : ℝ≥0} (hc : F.IsHConcentrated H)
    (p : F.Slice ⟨0, mem_Iic.mpr le_rfl⟩) (z : F.SpaceTime) :
    ∃ m n : ℕ, z ∈ F.terminalNeighborhood p m n := by
  obtain ⟨m, hm⟩ := exists_nat_gt (-(z.time : ℝ))
  let s : Iic (0 : ℝ) := ⟨(0 : ℝ) - (m : ℝ≥0), by simp⟩
  have hs : s ≤ z.time := by
    change (0 : ℝ) - (m : ℝ≥0) ≤ (z.time : ℝ)
    push_cast
    linarith
  have hf := F.kernelProbability_wassersteinOnePrimal_ne_top hc s ⟨0, mem_Iic.mpr le_rfl⟩ z.time
    s.2 hs p z.point
  obtain ⟨A, hA, _⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (lt_top_iff_ne_top.mpr hf)
  obtain ⟨n, hn⟩ := exists_nat_gt A
  refine ⟨m, n, ?_⟩
  refine ⟨hs, ?_, hA.trans ?_⟩
  · change (z.time : ℝ) ≤ (0 : ℝ) + (0 : ℝ≥0)
    simp only [NNReal.coe_zero, add_zero]
    exact z.time.2
  · exact_mod_cast hn

/-- If a time slice of an exceptional set is null on these countably many
terminal neighborhoods, it is null on the whole time slice. The pole of
the tested probability may differ from the terminal pole used for the cover. -/
theorem slice_null_of_terminalNeighborhoods {H : ℝ≥0} (hc : F.IsHConcentrated H)
    (p : F.Slice ⟨0, mem_Iic.mpr le_rfl⟩) (E : Set F.SpaceTime) (s : Iic (0 : ℝ))
    (ν : Measure (F.Slice s))
    (h : ∀ m n : ℕ, ν {y | (⟨s,y⟩ : F.SpaceTime) ∈ E ∩ F.terminalNeighborhood p m n} = 0) :
    ν {y | (⟨s,y⟩ : F.SpaceTime) ∈ E} = 0 := by
  refine measure_mono_null (t := ⋃ m : ℕ, ⋃ n : ℕ,
    {y | (⟨s,y⟩ : F.SpaceTime) ∈ E ∩ F.terminalNeighborhood p m n}) ?_
    (measure_iUnion_null (fun m => measure_iUnion_null (h m)))
  intro y hy
  obtain ⟨m, n, hmn⟩ := F.exists_mem_terminalNeighborhood hc p ⟨s,y⟩
  exact mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨n, hy, hmn⟩⟩

end Bamler.MetricFlow
