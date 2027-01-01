/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.Order.Zorn
import Mathlib.Topology.Compactness.Compact

/-!
# Relative compactness from a local lower mass bound

Finite mass bounds the number of disjoint balls with a uniform positive mass.
A maximal separated family therefore gives a finite cover by doubled open balls.
Compact closures of those doubled balls imply relative compactness in the same
space. No completeness, properness, or finite-distance hypothesis is needed.
-/

set_option autoImplicit false
noncomputable section
open Set Metric
open scoped ENNReal

namespace MeasureTheory

/-- Uniform positive mass of small balls inside one finite-mass set gives a finite
cover by doubled open balls, with every center in the original set. -/
theorem exists_finite_eball_cover_of_mass_lower_bound
    {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) {S U : Set X} {ρ m : ℝ≥0∞}
    (hρ : 0 < ρ) (hm : 0 < m) (hU : μ U ≠ ∞)
    (hlower : ∀ x ∈ S, m ≤ μ (Metric.eball x ρ))
    (hsub : ∀ x ∈ S, Metric.eball x ρ ⊆ U) :
    ∃ C : Set X, C ⊆ S ∧ C.Finite ∧ S ⊆ ⋃ x ∈ C, Metric.eball x (2 * ρ) := by
  classical
  let P (C : Set X) := C ⊆ S ∧ C.Pairwise (fun x y => 2 * ρ ≤ edist x y)
  obtain ⟨C, hC, hmax⟩ := zorn_subset {C | P C} (by
    intro c hc hchain
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun _ => Set.subset_sUnion_of_mem⟩
    · rintro x ⟨A, hA, hx⟩
      exact (hc hA).1 hx
    · rintro x ⟨A, hA, hx⟩ y ⟨B, hB, hy⟩ hxy
      obtain rfl | hne := eq_or_ne A B
      · exact (hc hA).2 hx hy hxy
      rcases hchain hA hB hne with hAB | hBA
      · exact (hc hB).2 (hAB hx) hy hxy
      · exact (hc hA).2 hx (hBA hy) hxy)
  have hfinite : C.Finite := by
    have hdisj : Pairwise (fun x y : C => Disjoint (Metric.eball (x : X) ρ)
        (Metric.eball (y : X) ρ)) := by
      intro x y hxy
      apply Metric.eball_disjoint
      simpa only [two_mul] using hC.2 x.property y.property (Subtype.coe_ne_coe.mpr hxy)
    have hmass := Measure.finite_const_le_meas_of_disjoint_iUnion μ hm
      (fun x : C => isOpen_eball.measurableSet) hdisj
      (ne_top_of_le_ne_top hU (measure_mono (iUnion_subset fun x => hsub x (hC.1 x.property))))
    have hall : {x : C | m ≤ μ (Metric.eball (x : X) ρ)} = univ :=
      Set.eq_univ_of_forall fun x => hlower x (hC.1 x.property)
    rw [hall] at hmass
    exact Set.finite_coe_iff.mp (Set.finite_univ_iff.mp hmass)
  refine ⟨C, hC.1, hfinite, ?_⟩
  intro x hx
  by_contra hout
  have hfar : ∀ y ∈ C, 2 * ρ ≤ edist x y := by
    intro y hy
    exact le_of_not_gt fun h => hout (mem_iUnion₂.mpr ⟨y, hy, h⟩)
  have hins : P (insert x C) := by
    refine ⟨insert_subset hx hC.1, ?_⟩
    intro y hy z hz hyz
    rcases hy with rfl | hy
    · rcases hz with rfl | hz
      · exact (hyz rfl).elim
      · exact hfar z hz
    · rcases hz with rfl | hz
      · simpa only [edist_comm] using hfar y hy
      · exact hC.2 hy hz hyz
  have hxC := hmax hins (subset_insert x C) (mem_insert x C)
  have hzero : 0 < 2 * ρ := by positivity
  exact hout (mem_iUnion₂.mpr ⟨x, hxC, Metric.mem_eball_self hzero⟩)

/-- Compact closures of the doubled balls and a uniform lower mass for their
half-radius balls force compact closure in the same ambient topology. -/
theorem isCompact_closure_of_eball_mass_lower_bound
    {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) {S U : Set X} {ρ m : ℝ≥0∞}
    (hρ : 0 < ρ) (hm : 0 < m) (hU : μ U ≠ ∞)
    (hlower : ∀ x ∈ S, m ≤ μ (Metric.eball x ρ))
    (hsub : ∀ x ∈ S, Metric.eball x ρ ⊆ U)
    (hcompact : ∀ x ∈ S, IsCompact (closure (Metric.eball x (2 * ρ)))) :
    IsCompact (closure S) := by
  obtain ⟨C, hCS, hC, hcover⟩ :=
    exists_finite_eball_cover_of_mass_lower_bound μ hρ hm hU hlower hsub
  have hK := hC.isCompact_biUnion (fun x hx => hcompact x (hCS hx))
  apply hK.of_isClosed_subset isClosed_closure
  rw [← hC.closure_biUnion]
  exact closure_mono hcover

end MeasureTheory
