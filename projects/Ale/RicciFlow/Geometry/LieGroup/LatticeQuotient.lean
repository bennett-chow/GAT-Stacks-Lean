/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.Manifold.OrbitIdentification
import RicciFlow.Topology.Covering.LocalQuotient
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-! # A literal compact left quotient from a covering map

The exact left-coset fibers of a surjective local diffeomorphism give the
actual discrete subgroup, its properly discontinuous left action, and a
smooth identification with the existing quotient manifold. Compactness is
transported to that same quotient, with no additional lattice assumption.
-/

noncomputable section
open Set Manifold MulAction
open scoped Manifold ContDiff
namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [T2Space G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ P K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace K M] [T2Space M] [CompactSpace M]
private local instance (Γ : Subgroup G) : ContMDiffConstSMul I ∞ Γ G :=
  ⟨fun a => contMDiff_mul_left (I := I) (n := ∞) (a := (a : G))⟩

/-- Exact left-coset fibers construct a discrete cocompact subgroup quotient
smoothly identified with the original compact target, on every representative.
No normality, simple connectedness or nilpotence is needed for this bridge. -/
theorem exists_compact_left_quotient_of_fibers
    (Γ : Subgroup G) (p : G → M) (hp : IsLocalDiffeomorph I J ∞ p)
    (hsurj : Function.Surjective p)
    (hfiber : ∀ x y : G, p x = p y ↔ x * y⁻¹ ∈ Γ) :
    IsQuotientCoveringMap p Γ ∧ DiscreteTopology Γ ∧
      ∃ hproper : ProperlyDiscontinuousSMul Γ G,
        let _ := hproper
        CompactSpace (orbitRel.Quotient Γ G) ∧
          ∃ e : orbitRel.Quotient Γ G ≃ₘ⟮I, J⟯ M,
            ∀ x : G, e (Quotient.mk (orbitRel Γ G) x) = p x := by
  have horbit (x y : G) : p x = p y ↔ x ∈ orbit Γ y := by
    rw [hfiber]
    constructor
    · intro h
      exact ⟨⟨x * y⁻¹, h⟩, by change (x * y⁻¹) * y = x; simp [mul_assoc]⟩
    · rintro ⟨a, rfl⟩
      change ((a : G) * y) * y⁻¹ ∈ Γ
      simpa only [mul_inv_cancel_right] using a.property
  have hcover := hp.isLocalHomeomorph.isQuotientCoveringMap_of_fibers hsurj
    (fun {x y} => horbit x y)
  have hset : (Γ : Set G) = p ⁻¹' {p 1} := by
    ext x
    simpa using (hfiber x 1).symm
  have hc : IsCoveringMap p := IsQuotientCoveringMap.isCoveringMap p Γ hcover
  have hdisc : DiscreteTopology (p ⁻¹' {p 1}) :=
    (hc (p 1)).discreteTopology_fiber
  rw [← hset] at hdisc
  let : DiscreteTopology Γ := hdisc
  have hclosed : IsClosed (Γ : Set G) := by
    rw [hset]
    exact isClosed_singleton.preimage hp.contMDiff.continuous
  have hproper : ProperlyDiscontinuousSMul Γ G :=
    Γ.properlyDiscontinuousSMul_of_tendsto_cofinite
      (hclosed.tendsto_coe_cofinite_of_isDiscrete (show IsDiscrete (Γ : Set G) from ⟨hdisc⟩))
  let : ProperlyDiscontinuousSMul Γ G := hproper
  obtain ⟨e, he⟩ := MulAction.exists_orbitQuotient_diffeomorph hp hsurj horbit
  refine ⟨hcover, hdisc, hproper, ?_, e, he⟩
  exact e.toHomeomorph.symm.compactSpace

end LieGroup
