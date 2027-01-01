/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.Covering.LocalQuotient
import Mathlib.Topology.Algebra.Group.Basic

/-! # Actual orbit coverings and discrete stabilizers -/

open Set Topology
namespace MulAction
variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MulAction G X]

/-- A surjective locally invertible orbit evaluation is a genuine covering,
and its actual stabilizer is discrete in the original group topology. The
proof constructs the free right-translation fiber action. -/
theorem isCoveringMap_orbit_of_isLocalHomeomorph (p : X)
    (hlocal : IsLocalHomeomorph (fun g : G => g • p))
    (hsurj : Function.Surjective (fun g : G => g • p)) :
    IsCoveringMap (fun g : G => g • p) ∧ DiscreteTopology (stabilizer G p) := by
  let Γ := stabilizer G p
  let _ : MulAction Γ G := {
    smul := fun h g => g * (h : G)⁻¹
    one_smul := by
      intro g
      change g * (1 : G)⁻¹ = g
      simp
    mul_smul := by
      intro h k g
      change g * ((h : G) * (k : G))⁻¹ = (g * (k : G)⁻¹) * (h : G)⁻¹
      simp [mul_assoc] }
  let _ : ContinuousConstSMul Γ G := ⟨fun h => continuous_id.mul continuous_const⟩
  let _ : IsCancelSMul Γ G := ⟨fun g h k heq => by
    apply Subtype.ext
    exact inv_injective (mul_left_cancel heq)⟩
  have hfib {g h : G} : g • p = h • p ↔ g ∈ orbit Γ h := by
    constructor
    · intro heq
      have hmem : g⁻¹ * h ∈ Γ := by
        change (g⁻¹ * h) • p = p
        rw [mul_smul, ← heq, inv_smul_smul]
      refine ⟨⟨g⁻¹ * h, hmem⟩, ?_⟩
      change h * (g⁻¹ * h)⁻¹ = g
      simp
    · rintro ⟨k, rfl⟩
      change (h * (k : G)⁻¹) • p = h • p
      rw [mul_smul]
      have hk : (k : G)⁻¹ • p = p := (stabilizer G p).inv_mem k.property
      rw [hk]
  have hcov := (hlocal.isQuotientCoveringMap_of_fibers hsurj hfib).isCoveringMap
  refine ⟨hcov, ?_⟩
  exact (hcov p).discreteTopology_fiber

end MulAction
