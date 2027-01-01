/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityWeakHeatTimeSupport

/-! # One common closed bad-time set for a whole spatial-test family

The interior is essential: separate local constancy for each spatial test at
one time does not give one neighborhood working for every spatial test.
-/
noncomputable section
open Set Filter
open scoped Topology
namespace RicciFlow.VolumeDichotomy

/-- One common open time region where all primitive tests are locally constant. -/
def weakHeatTimeFamilyConstantLocus {I T : Type*} [TopologicalSpace T]
    (H : I → T → ℝ) : Set T := interior (⋂ i, weakHeatTimeConstantLocus (H i))

/-- The common closed bad-time set, chosen before any spatial test. -/
def weakHeatTimeFamilySupport {I T : Type*} [TopologicalSpace T]
    (H : I → T → ℝ) : Set T := (weakHeatTimeFamilyConstantLocus H)ᶜ

theorem weakHeatTimeFamilySupport_isClosed {I T : Type*} [TopologicalSpace T]
    (H : I → T → ℝ) : IsClosed (weakHeatTimeFamilySupport H) := isOpen_interior.isClosed_compl

/-- Every individual primitive support is contained in the common closed set. -/
theorem weakHeatTimePrimitiveSupport_subset_familySupport
    {I T : Type*} [TopologicalSpace T] (H : I → T → ℝ) (i : I) :
    weakHeatTimePrimitiveSupport (H i) ⊆ weakHeatTimeFamilySupport H := by
  intro t ht hgood
  exact ht (mem_iInter.mp (interior_subset hgood) i)

/-- The same common open region works simultaneously for every index. -/
theorem weakHeatTime_family_locallyConstant_on_common_region
    {I T : Type*} [TopologicalSpace T] (H : I → T → ℝ) :
    ∀ i, IsLocallyConstant (fun t : weakHeatTimeFamilyConstantLocus H => H i t.val) := by
  intro i
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro t
  have ht : t.val ∈ weakHeatTimeConstantLocus (H i) :=
    mem_iInter.mp (interior_subset t.property) i
  exact continuous_subtype_val.continuousAt.tendsto.eventually ht

/-- Simultaneous support contradiction. A single relative patch is chosen
before the index, and connected gap filling yields a single common open
neighborhood for every index. -/
theorem weakHeatTime_familySupport_eq_empty_of_support_patch
    {I T : Type*} [TopologicalSpace T] [LocallyConnectedSpace T] {H : I → T → ℝ}
    (hH : ∀ i, Continuous (H i))
    (hpatch : (weakHeatTimeFamilySupport H).Nonempty →
      ∃ V : Set T, IsOpen V ∧ (weakHeatTimeFamilySupport H ∩ V).Nonempty ∧
        ∀ i, ∀ s ∈ weakHeatTimeFamilySupport H ∩ V,
          ∀ t ∈ weakHeatTimeFamilySupport H ∩ V, H i s = H i t) :
    weakHeatTimeFamilySupport H = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  let S := weakHeatTimeFamilySupport H
  obtain ⟨V, hV, ⟨t, htS, htV⟩, hret⟩ := hpatch ⟨x, hx⟩
  obtain ⟨W, hWV, hW, htW, hWconn⟩ :=
    (locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp inferInstance) t V (hV.mem_nhds htV)
  have : PreconnectedSpace W := Subtype.preconnectedSpace hWconn.isPreconnected
  let S' : Set W := {s | s.val ∈ S}
  have hconst : ∀ i, ∀ s : W, H i s.val = H i t := by
    intro i
    apply weakHeatTime_constant_of_retained_constant ((hH i).comp continuous_subtype_val)
      (S := S') (C := H i t) ⟨⟨t, htW⟩, htS⟩
    · intro s hs
      exact hret i s.val ⟨hs, hWV s.property⟩ t ⟨htS, htV⟩
    · intro s hs
      have hsGood : s.val ∈ weakHeatTimeFamilyConstantLocus H := by
        change ¬s.val ∈ (weakHeatTimeFamilyConstantLocus H)ᶜ at hs
        exact not_not.mp hs
      have hsi : s.val ∈ weakHeatTimeConstantLocus (H i) :=
        mem_iInter.mp (interior_subset hsGood) i
      exact continuous_subtype_val.continuousAt.tendsto.eventually hsi
  have hWgood : W ⊆ ⋂ i, weakHeatTimeConstantLocus (H i) := by
    intro s hs
    apply mem_iInter.mpr
    intro i
    change ∀ᶠ u in 𝓝 s, H i u = H i s
    filter_upwards [hW.mem_nhds hs] with u hu
    exact (hconst i ⟨u, hu⟩).trans (hconst i ⟨s, hs⟩).symm
  exact htS (mem_interior.mpr ⟨W, hWgood, hW, htW⟩)

end RicciFlow.VolumeDichotomy
