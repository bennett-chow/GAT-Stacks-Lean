/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Tactic

/-! # The closed time support contradiction for a continuous primitive defect

The closed support is the set where the primitive defect fails to be locally
constant. The relatively open patch hypothesis is precisely the equality of
retained primitive values, rather than local weak solvability as an assumption.
-/
noncomputable section
open Set Filter
open scoped Topology
namespace RicciFlow.VolumeDichotomy

/-- Times at which the primitive defect is locally constant. -/
def weakHeatTimeConstantLocus {T : Type*} [TopologicalSpace T] (H : T → ℝ) : Set T :=
  {t | ∀ᶠ s in 𝓝 t, H s = H t}

/-- The closed support of the primitive time defect. -/
def weakHeatTimePrimitiveSupport {T : Type*} [TopologicalSpace T] (H : T → ℝ) : Set T :=
  (weakHeatTimeConstantLocus H)ᶜ

theorem weakHeatTimeConstantLocus_isOpen {T : Type*} [TopologicalSpace T] (H : T → ℝ) :
    IsOpen (weakHeatTimeConstantLocus H) := by
  apply isOpen_iff_mem_nhds.mpr
  intro t ht
  filter_upwards [ht, ht.eventually_nhds] with s hst hs
  exact hs.mono (fun u hu => hu.trans hst.symm)

theorem weakHeatTimePrimitiveSupport_isClosed {T : Type*} [TopologicalSpace T] (H : T → ℝ) :
    IsClosed (weakHeatTimePrimitiveSupport H) :=
  (weakHeatTimeConstantLocus_isOpen H).isClosed_compl

/-- A continuous scalar function on a connected domain that is constant on
the retained set and locally constant off it is constant on the whole domain.
No interval gap cover is an input. -/
theorem weakHeatTime_constant_of_retained_constant
    {T : Type*} [TopologicalSpace T] [PreconnectedSpace T] {H : T → ℝ}
    (hH : Continuous H) {S : Set T} (hS : S.Nonempty) {C : ℝ}
    (hret : ∀ t ∈ S, H t = C)
    (hgap : ∀ t ∉ S, ∀ᶠ s in 𝓝 t, H s = H t) : ∀ t, H t = C := by
  intro t
  by_contra ht
  have hclosed : IsClosed {s | H s = H t} := isClosed_eq hH continuous_const
  have hopen : IsOpen {s | H s = H t} := by
    apply isOpen_iff_mem_nhds.mpr
    intro s hs
    have hsS : s ∉ S := by
      intro hsS
      exact ht (hs.symm.trans (hret s hsS))
    exact (hgap s hsS).mono (fun u hu => hu.trans hs)
  have hall : {s | H s = H t} = univ :=
    (show IsClopen {s | H s = H t} from ⟨hclosed, hopen⟩).eq_univ ⟨t, rfl⟩
  obtain ⟨s, hs⟩ := hS
  have hst : H s = H t := by
    have : s ∈ ({s | H s = H t} : Set T) := hall ▸ mem_univ s
    exact this
  exact ht (hst.symm.trans (hret s hs))

/-- Baire's output on every nonempty closed bad set forces the entire
primitive defect to be locally constant. The proof applies the patch output
to its own closed support, fills the complementary gaps by continuity and
connectedness, and contradicts membership in that support. -/
theorem weakHeatTime_locallyConstant_of_closed_patch
    {T : Type*} [TopologicalSpace T] [LocallyConnectedSpace T] {H : T → ℝ}
    (hH : Continuous H)
    (hpatch : ∀ S : Set T, IsClosed S → S.Nonempty →
      ∃ V : Set T, IsOpen V ∧ (S ∩ V).Nonempty ∧
        ∀ s ∈ S ∩ V, ∀ t ∈ S ∩ V, H s = H t) : IsLocallyConstant H := by
  apply (IsLocallyConstant.iff_eventually_eq H).mpr
  intro x
  by_contra hx
  let S := weakHeatTimePrimitiveSupport H
  have hxS : x ∈ S := hx
  obtain ⟨V, hV, ⟨t, htS, htV⟩, hret⟩ :=
    hpatch S (weakHeatTimePrimitiveSupport_isClosed H) ⟨x, hxS⟩
  obtain ⟨W, hWV, hW, htW, hWconn⟩ :=
    (locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp inferInstance) t V (hV.mem_nhds htV)
  have : PreconnectedSpace W := Subtype.preconnectedSpace hWconn.isPreconnected
  let S' : Set W := {s | s.val ∈ S}
  have hconst : ∀ s : W, H s.val = H t := by
    apply weakHeatTime_constant_of_retained_constant (hH.comp continuous_subtype_val)
      (S := S') (C := H t) ⟨⟨t, htW⟩, htS⟩
    · intro s hs
      exact hret s.val ⟨hs, hWV s.property⟩ t ⟨htS, htV⟩
    · intro s hs
      have hsGood : s.val ∈ weakHeatTimeConstantLocus H := by
        change ¬s.val ∈ (weakHeatTimeConstantLocus H)ᶜ at hs
        exact not_not.mp hs
      exact continuous_subtype_val.continuousAt.tendsto.eventually hsGood
  apply htS
  change ∀ᶠ s in 𝓝 t, H s = H t
  filter_upwards [hW.mem_nhds htW] with s hs
  exact hconst ⟨s, hs⟩

end RicciFlow.VolumeDichotomy
