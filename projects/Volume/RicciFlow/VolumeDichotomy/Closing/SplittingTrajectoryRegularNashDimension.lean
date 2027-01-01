/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.Spacetime.SliceTransition
import RicciFlow.Bamler.MetricFlow.RegularChartMeasure

/-! # Ambient dimension from positive chart mass and a full-mass atlas

The measure may be the actual moving-pole transition row. No domination by
a distinguished law is used. Empty atlas charts require no dimension claim.
-/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Topology
namespace RicciFlow.VolumeDichotomy.Closing
universe u
variable {J : Set ℝ} {F : MetricFlow.{u} J}
attribute [local instance] borelOf

/-- A positive-mass regular chart has the dimension of any full-mass regular
atlas. Dimension equality is proved at an actual overlap point, using native
local Myers–Steenrod chart uniqueness. -/
theorem regularChart_dim_eq_of_positive_mass_and_full_mass_atlas
    (φ : F.RegularChart) {s : ℝ} (hs : s ∈ φ.times)
    (hacc : IsLeftAccumulationTime J s)
    (μ : Measure (F.Slice ⟨s, φ.times_subset hs⟩)) [IsProbabilityMeasure μ]
    {ι : Type*} (ψ : ι → F.RegularChart) (hψ : ∀ i, s ∈ (ψ i).times) (n : ℕ)
    (hdim : ∀ i, (ψ i).Carrier → (ψ i).dim = n)
    (hpositive : 0 < μ (range (φ.slice ⟨s, hs⟩)))
    (hfull : μ (⋃ i, range ((ψ i).slice ⟨s, hψ i⟩ : (ψ i).Carrier →
        F.Slice ⟨s, φ.times_subset hs⟩)) = 1) :
    φ.dim = n := by
  classical
  let S := range (φ.slice ⟨s, hs⟩)
  let U : Set (F.Slice ⟨s, φ.times_subset hs⟩) := ⋃ i,
    range ((ψ i).slice ⟨s, hψ i⟩ : (ψ i).Carrier →
        F.Slice ⟨s, φ.times_subset hs⟩)
  have hS : MeasurableSet S := (φ.isOpenEmbedding_slice hs hacc).isOpen_range.measurableSet
  by_contra hnot
  have hsub : U ⊆ Sᶜ := by
    intro x hx hxS
    obtain ⟨a, ha⟩ := hxS
    obtain ⟨i, b, hb⟩ := mem_iUnion.mp hx
    have heq : φ.toSpaceTime (a, ⟨s, hs⟩) = (ψ i).toSpaceTime (b, ⟨s, hψ i⟩) := by
      exact congrArg (fun y : F.Slice ⟨s, φ.times_subset hs⟩ =>
        (⟨⟨s, φ.times_subset hs⟩, y⟩ : F.SpaceTime)) (ha.trans hb.symm)
    exact hnot ((φ.dim_eq_of_toSpaceTime_eq (ψ i) hs (hψ i) heq).trans (hdim i b))
  have hmono : μ U ≤ μ Sᶜ := measure_mono hsub
  change μ U = 1 at hfull
  rw [hfull] at hmono
  have hcomp : μ Sᶜ = 1 := le_antisymm prob_le_one hmono
  have hzero : μ S = 0 := by
    have h := (prob_compl_eq_zero_iff hS.compl).mpr hcomp
    simpa only [compl_compl] using h
  exact (ne_of_gt hpositive) hzero

end RicciFlow.VolumeDichotomy.Closing
