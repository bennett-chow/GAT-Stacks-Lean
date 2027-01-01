/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Alternating.Basic
public import Mathlib.Topology.VectorBundle.ContinuousAlternatingMap
public import Mathlib.Topology.VectorBundle.Constructions

/-! # Evaluation of continuous alternating bundle sections

The fibre vectors and form retain their original topologies. Evaluation is checked in the
original bundle coordinates, over an arbitrary continuous base map supplied by the hypotheses.
-/

public section

open Bundle Filter
open scoped Topology
namespace Smoothability
variable {𝕜 ι : Type*} [NontriviallyNormedField 𝕜] [Fintype ι]
  {B : Type*} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle 𝕜 F E]
  {X : Type*} [TopologicalSpace X] {b : X → B} {s : Set X} {x₀ : X}
  {η : ∀ x, E (b x) [⋀^ι]→L[𝕜] 𝕜} {v : ι → ∀ x, E (b x)}
/-- Evaluation of a continuous alternating-bundle map on continuous fibre vectors is continuous,
within an arbitrary set and over an arbitrary base map. -/
theorem continuousWithinAt_bundleAlternating_eval
    (hη : ContinuousWithinAt (fun x => TotalSpace.mk' (F [⋀^ι]→L[𝕜] 𝕜)
      (E := fun y => E y [⋀^ι]→L[𝕜] 𝕜) (b x) (η x)) s x₀)
    (hv : ∀ i, ContinuousWithinAt (fun x => TotalSpace.mk' F (b x) (v i x)) s x₀) :
    ContinuousWithinAt (fun x => η x (fun i => v i x)) s x₀ := by
  have hη' := (continuousWithinAt_continuousAlternatingMap_bundle
    (E₂ := Bundle.Trivial B 𝕜) _).mp hη
  have hv' i := ((FiberBundle.continuousWithinAt_totalSpace F _).mp (hv i)).2
  have h := hη'.2.eval (continuousWithinAt_pi.mpr hv')
  let e := trivializationAt F E (b x₀)
  have heq : (fun x => η x (fun i => v i x)) =ᶠ[𝓝[s] x₀]
      (fun x => ContinuousAlternatingMap.inCoordinates F 𝕜
        (E₁ := E) (E₂ := Bundle.Trivial B 𝕜)
        (b x₀) (b x) (b x₀) (b x) (η x)
          (fun i => (e ⟨b x, v i x⟩).2)) := by
    filter_upwards [hη'.1 (e.open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt F E (b x₀)))] with x hx
    simp only [ContinuousAlternatingMap.inCoordinates,
      Bundle.Trivial.eq_trivialization B 𝕜 (trivializationAt 𝕜 (Bundle.Trivial B 𝕜) (b x₀)),
      Bundle.Trivial.continuousLinearMapAt_trivialization,
      ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
      ContinuousLinearMap.id_apply]
    congr 1
    funext i
    change v i x = e.symmL 𝕜 (b x) ((e ⟨b x, v i x⟩).2)
    rw [e.symmL_apply hx, e.symm_apply_apply_mk hx]
  apply h.congr_of_eventuallyEq heq
  simp only [ContinuousAlternatingMap.inCoordinates,
    Bundle.Trivial.eq_trivialization B 𝕜 (trivializationAt 𝕜 (Bundle.Trivial B 𝕜) (b x₀)),
    Bundle.Trivial.continuousLinearMapAt_trivialization,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
      ContinuousLinearMap.id_apply]
  congr 1
  funext i
  change v i x₀ = e.symmL 𝕜 (b x₀) ((e ⟨b x₀, v i x₀⟩).2)
  rw [e.symmL_apply (mem_baseSet_trivializationAt F E (b x₀)),
    e.symm_apply_apply_mk (mem_baseSet_trivializationAt F E (b x₀))]

/-- Continuity of alternating-bundle evaluation at a point. -/
theorem continuousAt_bundleAlternating_eval
    (hη : ContinuousAt (fun x => TotalSpace.mk' (F [⋀^ι]→L[𝕜] 𝕜)
      (E := fun y => E y [⋀^ι]→L[𝕜] 𝕜) (b x) (η x)) x₀)
    (hv : ∀ i, ContinuousAt (fun x => TotalSpace.mk' F (b x) (v i x)) x₀) :
    ContinuousAt (fun x => η x (fun i => v i x)) x₀ := by
  rw [← continuousWithinAt_univ] at hη ⊢
  exact continuousWithinAt_bundleAlternating_eval hη
    (fun i => (hv i).continuousWithinAt)

/-- Continuity of alternating-bundle evaluation on an arbitrary set. -/
theorem continuousOn_bundleAlternating_eval
    (hη : ContinuousOn (fun x => TotalSpace.mk' (F [⋀^ι]→L[𝕜] 𝕜)
      (E := fun y => E y [⋀^ι]→L[𝕜] 𝕜) (b x) (η x)) s)
    (hv : ∀ i, ContinuousOn (fun x => TotalSpace.mk' F (b x) (v i x)) s) :
    ContinuousOn (fun x => η x (fun i => v i x)) s :=
  fun x hx => continuousWithinAt_bundleAlternating_eval (hη x hx) (fun i => hv i x hx)

/-- Global continuity of alternating-bundle evaluation. -/
theorem continuous_bundleAlternating_eval
    (hη : Continuous (fun x => TotalSpace.mk' (F [⋀^ι]→L[𝕜] 𝕜)
      (E := fun y => E y [⋀^ι]→L[𝕜] 𝕜) (b x) (η x)))
    (hv : ∀ i, Continuous (fun x => TotalSpace.mk' F (b x) (v i x))) :
    Continuous (fun x => η x (fun i => v i x)) :=
  continuous_iff_continuousAt.mpr fun _ =>
    continuousAt_bundleAlternating_eval hη.continuousAt (fun i => (hv i).continuousAt)

end Smoothability

