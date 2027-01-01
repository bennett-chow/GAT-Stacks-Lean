/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Logic.Equiv.PartialEquiv

/-! # Actual evaluation charts on a group of global transformations

This constructs only the algebraic partial equivalence. Openness and smooth
compatibility are separate obligations for the eventual transformation-group
atlas; no inherited homeomorphism-group topology is used here.
-/

noncomputable section
open Set
namespace Homeomorph
variable {R M : Type*} [TopologicalSpace M]

/-- A one-point evaluation chart for a family of actual group elements,
translated by a group element. Injectivity follows from the given genuine
evaluation partial equivalence; it is not an assumption about faithfulness
of a local operation. -/
def evaluationChart (G : Subgroup (M ≃ₜ M)) (Φ : R → G) (p₀ : M)
    (e : PartialEquiv R M)
    (he : ∀ t ∈ e.source, (Φ t : M ≃ₜ M) p₀ = e t) (g : G) : PartialEquiv G R := by
  have hcoord (t : R) (ht : t ∈ e.source) :
      e.symm (((g⁻¹ * (g * Φ t) : G) : M ≃ₜ M) p₀) = t := by
    rw [inv_mul_cancel_left, he t ht]
    exact e.left_inv ht
  exact
    { toFun := fun h => e.symm (((g⁻¹ * h : G) : M ≃ₜ M) p₀)
      invFun := fun t => g * Φ t
      source := (fun t => g * Φ t) '' e.source
      target := e.source
      map_source' := by
        rintro _ ⟨t, ht, rfl⟩
        exact (hcoord t ht).symm ▸ ht
      map_target' := fun t ht => ⟨t, ht, rfl⟩
      left_inv' := by
        rintro _ ⟨t, ht, rfl⟩
        exact congrArg (fun s => g * Φ s) (hcoord t ht)
      right_inv' := hcoord }

/-- When the coordinate family starts at the identity, the chart translated
by g actually contains g. This supplies the covering property of the atlas. -/
theorem mem_evaluationChart_source [Zero R]
    (G : Subgroup (M ≃ₜ M)) (Φ : R → G) (p₀ : M)
    (e : PartialEquiv R M)
    (he : ∀ t ∈ e.source, (Φ t : M ≃ₜ M) p₀ = e t)
    (hzero : Φ 0 = 1) (hsource : 0 ∈ e.source) (g : G) :
    g ∈ (evaluationChart G Φ p₀ e he g).source := by
  refine ⟨0, hsource, ?_⟩
  change g * Φ 0 = g
  rw [hzero, mul_one]

end Homeomorph
