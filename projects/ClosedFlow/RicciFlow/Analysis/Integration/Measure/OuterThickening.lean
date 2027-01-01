/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Thickening

/-! # Outer neighborhoods are controlled by the actual frontier -/
set_option autoImplicit false
noncomputable section
open Set
namespace RicciFlow.Analysis.Integration.Measure

/-- Every exterior point in a positive thickening has an actual nearby
frontier point. This includes the frontier itself and does not assume convexity. -/
theorem exists_frontier_point_of_outer_thickening
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Set E} {x : E} {ε : ℝ} (hx : x ∈ Metric.thickening ε S) (hxS : x ∉ S) :
    ∃ z ∈ frontier S, dist x z < ε := by
  obtain ⟨y, hy, _⟩ := Metric.mem_thickening_iff.mp hx
  have hne : S.Nonempty := ⟨y, hy⟩
  have hc : Sᶜ ≠ univ := by
    intro h
    have hh : y ∈ Sᶜ := by rw [h]; trivial
    exact hh hy
  obtain ⟨z, hz, hd⟩ := exists_mem_frontier_infDist_compl_eq_dist
    (s := Sᶜ) hxS hc
  rw [frontier_compl] at hz
  rw [compl_compl] at hd
  exact ⟨z, hz, hd ▸ (Metric.mem_thickening_iff_infDist_lt hne).mp hx⟩

/-- A finite frontier cover controls the outer thickening by the union of
thickenings of those same pieces. -/
theorem outer_thickening_subset_iUnion
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} {S : Set E} (K : ι → Set E) (hcover : frontier S ⊆ ⋃ i, K i) (ε : ℝ) :
    Metric.thickening ε S \ S ⊆ ⋃ i, Metric.thickening ε (K i) := by
  intro x hx
  obtain ⟨z, hz, hd⟩ := exists_frontier_point_of_outer_thickening hx.1 hx.2
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hz)
  exact mem_iUnion.mpr ⟨i, Metric.mem_thickening_iff.mpr ⟨z, hi, hd⟩⟩

end RicciFlow.Analysis.Integration.Measure
