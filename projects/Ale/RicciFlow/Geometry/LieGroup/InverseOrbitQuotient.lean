/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.LatticeQuotient

/-! # The actual lattice quotient of inverse evaluation

For a homomorphism into a group acting on the compact target, inverse
orbit evaluation has exactly the LEFT cosets of the pulled-back stabilizer
as fibers. The actual local diffeomorphism therefore constructs the literal
compact quotient and its smooth representative formula.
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
variable {A : Type*} [Group A] [MulAction A M]
private local instance (Γ : Subgroup G) : ContMDiffConstSMul I ∞ Γ G :=
  ⟨fun a => contMDiff_mul_left (I := I) (n := ∞) (a := (a : G))⟩

/-- Inverse evaluation along the actual homomorphism yields the compact
left quotient by the exact preimage of the original stabilizer. All maps
and subgroup membership refer to these original data. -/
theorem exists_compact_quotient_of_inverse_orbit
    (φ : G →* A) (p₀ : M)
    (hp : IsLocalDiffeomorph I J ∞ (fun x : G => (φ x)⁻¹ • p₀))
    (hsurj : Function.Surjective (fun x : G => (φ x)⁻¹ • p₀)) :
    let Γ := (stabilizer A p₀).comap φ
    IsQuotientCoveringMap (fun x : G => (φ x)⁻¹ • p₀) Γ ∧ DiscreteTopology Γ ∧
      ∃ hproper : ProperlyDiscontinuousSMul Γ G,
        let _ := hproper
        CompactSpace (orbitRel.Quotient Γ G) ∧
          ∃ e : orbitRel.Quotient Γ G ≃ₘ⟮I, J⟯ M,
            ∀ x : G, e (Quotient.mk (orbitRel Γ G) x) = (φ x)⁻¹ • p₀ := by
  dsimp only
  apply exists_compact_left_quotient_of_fibers ((stabilizer A p₀).comap φ)
    (fun x : G => (φ x)⁻¹ • p₀) hp hsurj
  intro x y
  change (φ x)⁻¹ • p₀ = (φ y)⁻¹ • p₀ ↔ φ (x * y⁻¹) • p₀ = p₀
  rw [map_mul, map_inv, mul_smul]
  constructor
  · intro h
    simpa only [smul_inv_smul] using (congrArg (fun z : M => φ x • z) h).symm
  · intro h
    simpa only [inv_smul_smul] using (congrArg (fun z : M => (φ x)⁻¹ • z) h).symm

end LieGroup
