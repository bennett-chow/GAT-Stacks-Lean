/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ModuleCohomology

/-! # The actual cohomology isomorphism induced by a homeomorphism -/

public section
noncomputable section

namespace Smoothability

variable (k : Type) [CommRing k] (n : ℕ)
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Pullback along a homeomorphism is surjective over every coefficient ring. -/
theorem singularModuleCohomologyMap_homeomorph_surjective (e : X ≃ₜ Y) :
    Function.Surjective (singularModuleCohomologyMap k n (ContinuousMap.ofClass e)) := by
  intro a
  refine ⟨singularModuleCohomologyMap k n (ContinuousMap.ofClass e.symm) a, ?_⟩
  have he : (ContinuousMap.ofClass e.symm).comp (ContinuousMap.ofClass e) =
      ContinuousMap.id X := by
    ext x
    exact e.symm_apply_apply x
  have h := LinearMap.congr_fun (singularModuleCohomologyMap_comp k n
    (ContinuousMap.ofClass e) (ContinuousMap.ofClass e.symm)) a
  rw [he, singularModuleCohomologyMap_id, LinearMap.id_apply] at h
  exact h.symm

/-- The canonical linear equivalence retains the original cohomological pullback. -/
@[expose] def singularModuleCohomologyHomeomorphEquiv (e : X ≃ₜ Y) :
    singularModuleCohomology k n Y ≃ₗ[k] singularModuleCohomology k n X :=
  LinearEquiv.ofBijective _ ⟨singularModuleCohomologyMap_homeomorph_injective k n e,
    singularModuleCohomologyMap_homeomorph_surjective k n e⟩

end Smoothability
