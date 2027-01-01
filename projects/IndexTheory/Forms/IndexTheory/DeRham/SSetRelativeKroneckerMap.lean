import IndexTheory.DeRham.SSetRelativeCohomologyMap
import IndexTheory.DeRham.SSetRelativeKronecker

/-! # Naturality of the relative Kronecker pairing -/

noncomputable section

open CategoryTheory

namespace IndexTheory.DeRham

universe u

variable {P Q : SSetPair.{u}}

/-- Pullback of relative cochains is adjoint to the actual map of relative chains. -/
theorem ssetRelativeKronecker_pullback (φ : P ⟶ Q) (k : ℕ)
    (f : ssetRelativeCochains Q k)
    (c : (P.chainComplex (ModuleCat.of ℝ (ULift.{u} ℝ))).X k) :
    ssetRelativeKronecker P k (ssetRelativeCochainPullback φ k f) c =
      ssetRelativeKronecker Q k f
        ((SSetPair.chainComplexMap φ (ModuleCat.of ℝ (ULift.{u} ℝ))).f k c) := by
  obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective
    ((P.chainComplexπ (ModuleCat.of ℝ (ULift.{u} ℝ))).f k)).mp inferInstance c
  have h := congrArg (fun g => (g.f k).hom x)
    (((SSetPair.chainComplexFunctorπ (ModuleCat.{u} ℝ)).app
      (ModuleCat.of ℝ (ULift.{u} ℝ))).naturality φ)
  change (Q.chainComplexπ (ModuleCat.of ℝ (ULift.{u} ℝ))).f k
      ((SSet.chainComplexMap φ.hom.right (ModuleCat.of ℝ (ULift.{u} ℝ))).f k x) =
    (SSetPair.chainComplexMap φ (ModuleCat.of ℝ (ULift.{u} ℝ))).f k
      ((P.chainComplexπ (ModuleCat.of ℝ (ULift.{u} ℝ))).f k x) at h
  rw [← h, ssetRelativeKronecker_projection, ssetRelativeKronecker_projection,
    ssetRelativeCochainPullback_coe, ssetKronecker_ssetCochainPullback]

/-- Pullback in relative cohomology is adjoint to the canonical map of relative homology. -/
theorem ssetRelativeKroneckerPairing_pullback (φ : P ⟶ Q) (k : ℕ)
    (α : ssetRelativeCohomology Q k)
    (z : P.homology (C := ModuleCat.{u} ℝ) (ModuleCat.of ℝ (ULift.{u} ℝ)) k) :
    ssetRelativeKroneckerPairing P k (ssetRelativeCohomologyPullback φ k α) z =
      ssetRelativeKroneckerPairing Q k α
        (SSetPair.homologyMap φ (ModuleCat.of ℝ (ULift.{u} ℝ)) k z) := by
  obtain ⟨f, rfl⟩ := ssetRelativeCocycleClass_surjective Q k α
  obtain ⟨c, rfl⟩ := complexCycleClass_surjective _ k z
  rw [ssetRelativeCohomologyPullback_class]
  change _ = ssetRelativeKroneckerPairing Q k (ssetRelativeCocycleClass Q k f)
    (HomologicalComplex.homologyMap
      (SSetPair.chainComplexMap φ (ModuleCat.of ℝ (ULift.{u} ℝ))) k
      (complexCycleClass _ k c))
  rw [homologyMap_complexCycleClass, ssetRelativeKroneckerPairing_apply,
    ssetRelativeKroneckerPairing_apply]
  exact ssetRelativeKronecker_pullback φ k f.val c.val

end IndexTheory.DeRham
