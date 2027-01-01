/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Topology.LocalHomeomorph.CompactFibers
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Compact support and summability of actual fiber sums -/
set_option autoImplicit false
noncomputable section
open Set Function
namespace RicciFlow.Analysis.Integration
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Compact support and local invertibility make every actual fiber sum finite. -/
theorem summable_fiber_of_compact_support [T1Space Y]
    {F : X → Y} (hF : Continuous F) {f : X → ℝ} (hf : HasCompactSupport f)
    (hloc : IsLocalHomeomorphOn F (tsupport f)) (y : Y) :
    Summable (fun x : F ⁻¹' {y} => f x) := by
  have hfin := RicciFlow.Topology.finite_compact_fiber hF hf hloc y
  apply summable_of_hasFiniteSupport
  apply (hfin.preimage Subtype.val_injective.injOn).subset
  intro x hx
  exact ⟨subset_closure hx, x.property⟩

/-- The actual fiber sum is supported in the compact image of the weight's
support, independently of whether the map is globally injective. -/
theorem hasCompactSupport_fiber_sum [T2Space Y]
    {F : X → Y} (hF : Continuous F) {f : X → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (fun y => ∑' x : F ⁻¹' {y}, f x) := by
  apply HasCompactSupport.of_support_subset_isCompact (hf.image hF)
  intro y hy
  by_contra h
  apply hy
  have hz : ∀ x : F ⁻¹' {y}, f x = 0 := by
    intro x
    by_contra hx
    exact h ⟨x, subset_closure hx, x.property⟩
  simp only [hz, tsum_zero]

/-- A nonnegative fiber sum dominates each actual preimage contribution. -/
theorem le_fiber_sum_of_compact_support [T1Space Y]
    {F : X → Y} (hF : Continuous F) {f : X → ℝ} (hf : HasCompactSupport f)
    (hloc : IsLocalHomeomorphOn F (tsupport f)) (hnonneg : ∀ x, 0 ≤ f x) (x : X) :
    f x ≤ ∑' z : F ⁻¹' {F x}, f z := by
  exact (summable_fiber_of_compact_support hF hf hloc (F x)).le_tsum
    (⟨x, rfl⟩ : F ⁻¹' {F x}) (fun z _ => hnonneg z)

end RicciFlow.Analysis.Integration
