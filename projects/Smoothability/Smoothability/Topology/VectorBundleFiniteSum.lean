/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.VectorBundleSection

/-! # Finite sums in the original vector bundle topology -/

public section
open Bundle

namespace Smoothability

section FiniteSum

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle F E] [VectorBundle 𝕜 F E]
  {X : Type*} [TopologicalSpace X] {b : X → B} {s : Set X}

include 𝕜 in
/-- A finite sum of continuous vectors over the same continuous base map is continuous. -/
theorem continuousOn_finset_sum_bundle {ι : Type*} (t : Finset ι)
    {v : ι → ∀ x, E (b x)} (hb : ContinuousOn b s)
    (hv : ∀ i ∈ t, ContinuousOn (fun x => TotalSpace.mk' F (b x) (v i x)) s) :
    ContinuousOn (fun x => TotalSpace.mk' F (b x) (∑ i ∈ t, v i x)) s := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty, Function.comp_def, zeroSection] using
      (Trivialization.continuous_zeroSection 𝕜 (F := F) (E := E)).comp_continuousOn hb
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact continuousOn_add_bundle (𝕜 := 𝕜) (hv i (Finset.mem_insert_self i t))
      (ih fun j hj => hv j (Finset.mem_insert_of_mem hj))

end FiniteSum

end Smoothability
