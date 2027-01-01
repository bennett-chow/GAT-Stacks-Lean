import IndexTheory.DeRham.SSetRelativeKronecker
import IndexTheory.DeRham.SSetRelativeCohomologySequence

/-! # Adjointness of the relative homology and cohomology connecting maps -/

noncomputable section

open CategoryTheory

namespace IndexTheory.DeRham

universe u

/-- The boundary of a relative homology class is obtained by lifting a cycle, taking its
boundary, and viewing that boundary as a cycle in the subspace. -/
theorem ssetRelativeHomologyConnecting_class (P : SSetPair.{u}) (k : ℕ)
    (c : complexCycles (P.chainComplex (ModuleCat.of ℝ (ULift.{u} ℝ))) (k + 1))
    (b : (ssetChains P.right).X (k + 1))
    (hb : (P.chainComplexπ (ModuleCat.of ℝ (ULift.{u} ℝ))).f (k + 1) b = c.val)
    (a : ssetCycles P.left k)
    (ha : (SSet.chainComplexMap P.hom (ModuleCat.of ℝ (ULift.{u} ℝ))).f k a.val =
      (ssetChains P.right).d (k + 1) k b) :
    P.homologyδ (ModuleCat.of ℝ (ULift.{u} ℝ)) (k + 1) k rfl
        (complexCycleClass _ (k + 1) c) = ssetCycleClass k a := by
  let C := P.chainComplex (ModuleCat.of ℝ (ULift.{u} ℝ))
  let A := ssetChains P.left
  have hc : C.d (k + 1) k c.val = 0 := (mem_complexCycles_succ C).mp c.2
  have hδ := (P.shortExact_chainComplexShortComplex
    (ModuleCat.of ℝ (ULift.{u} ℝ))).δ_apply (k + 1) k (by simp)
      c.val hc b hb a.val ha ((ComplexShape.down ℕ).next k) rfl
  have h₃ : C.homologyπ (k + 1) (C.cyclesMk c.val k (by simp) hc) =
      complexCycleClass C (k + 1) c := by
    apply (ModuleCat.mono_iff_injective (C.homologyι (k + 1))).mp inferInstance
    rw [complexCycleClass_homologyι]
    change (C.homologyπ (k + 1) ≫ C.homologyι (k + 1)) _ = _
    rw [HomologicalComplex.homology_π_ι]
    exact congrArg (C.pOpcycles (k + 1)) (C.i_cyclesMk c.val k (by simp) hc)
  have h₁ : ∀ ha₁ : A.d k ((ComplexShape.down ℕ).next k) a.val = 0,
      A.homologyπ k (A.cyclesMk a.val ((ComplexShape.down ℕ).next k) rfl ha₁) =
        ssetCycleClass k a := by
    intro ha₁
    apply (ModuleCat.mono_iff_injective (A.homologyι k)).mp inferInstance
    rw [ssetCycleClass_homologyι]
    change (A.homologyπ k ≫ A.homologyι k) _ = _
    rw [HomologicalComplex.homology_π_ι]
    exact congrArg (A.pOpcycles k) (A.i_cyclesMk a.val _ rfl ha₁)
  change P.homologyδ (ModuleCat.of ℝ (ULift.{u} ℝ)) (k + 1) k rfl
    (C.homologyπ (k + 1) (C.cyclesMk c.val k (by simp) hc)) =
      A.homologyπ k (A.cyclesMk a.val ((ComplexShape.down ℕ).next k) rfl _) at hδ
  rw [h₃] at hδ
  exact hδ.trans (h₁ _)

/-- The cohomology connecting homomorphism is adjoint to the homology boundary map,
with the signs of the canonical short exact sequences. -/
theorem ssetRelativeKroneckerPairing_connecting (P : SSetPair.{u}) (k : ℕ)
    (x : ssetCohomology P.left k)
    (z : P.homology (C := ModuleCat.{u} ℝ) (ModuleCat.of ℝ (ULift.{u} ℝ)) (k + 1)) :
    ssetRelativeKroneckerPairing P (k + 1) (ssetRelativeCohomologyConnecting P k x) z =
      ssetKroneckerPairing P.left k x
        (P.homologyδ (ModuleCat.of ℝ (ULift.{u} ℝ)) (k + 1) k rfl z) := by
  obtain ⟨α, rfl⟩ := ssetCocycleClass_surjective k x
  obtain ⟨f, hf⟩ := ssetCochainPullback_surjective_of_mono P.hom k α.val
  have hdf : ssetCoboundary P.right k f ∈ ssetRelativeCochains P (k + 1) := by
    change ssetCochainPullback P.hom (k + 1) (ssetCoboundary P.right k f) = 0
    exact (ssetCoboundary_ssetCochainPullback P.hom k f).symm.trans
      ((congrArg (ssetCoboundary P.left k) hf).trans α.2)
  let β : (ssetRelativeCoboundary P (k + 1)).ker :=
    ⟨⟨ssetCoboundary P.right k f, hdf⟩,
      Subtype.ext (ssetCoboundary_ssetCoboundary (X := P.right) k f)⟩
  let C := P.chainComplex (ModuleCat.of ℝ (ULift.{u} ℝ))
  let π := P.chainComplexπ (ModuleCat.of ℝ (ULift.{u} ℝ))
  let S := P.chainComplexShortComplex (ModuleCat.of ℝ (ULift.{u} ℝ))
  have hS := P.shortExact_chainComplexShortComplex (ModuleCat.of ℝ (ULift.{u} ℝ))
  obtain ⟨c, rfl⟩ := complexCycleClass_surjective C (k + 1) z
  obtain ⟨b, hb⟩ := (ModuleCat.epi_iff_surjective (π.f (k + 1))).mp inferInstance c.val
  have hdb : π.f k ((ssetChains P.right).d (k + 1) k b) = 0 := by
    have h := congrArg (fun g => g.hom b) (π.comm (k + 1) k)
    change C.d (k + 1) k (π.f (k + 1) b) =
      π.f k ((ssetChains P.right).d (k + 1) k b) at h
    rw [hb, (mem_complexCycles_succ C).mp c.2] at h
    exact h.symm
  have hex := ((HomologicalComplex.shortExact_iff_degreewise_shortExact S).mp hS k).exact
  obtain ⟨a, ha⟩ := (ShortComplex.moduleCat_exact_iff _).mp hex
    ((ssetChains P.right).d (k + 1) k b) hdb
  have hac : a ∈ ssetCycles P.left k :=
    hS.d_eq_zero_of_f_eq_d_apply (k + 1) k b a ha ((ComplexShape.down ℕ).next k)
  let a' : ssetCycles P.left k := ⟨a, hac⟩
  rw [ssetRelativeCohomologyConnecting_class P k α f hf β rfl,
    ssetRelativeKroneckerPairing_apply,
    ssetRelativeHomologyConnecting_class P k c b hb a' ha,
    ssetKroneckerPairing_apply]
  rw [← hb, ssetRelativeKronecker_projection]
  change ssetKronecker P.right (k + 1) (ssetCoboundary P.right k f) b =
    ssetKronecker P.left k α.val a
  rw [ssetKronecker_ssetCoboundary, ← ha]
  change ssetKronecker P.right k f
    ((SSet.chainComplexMap P.hom (ModuleCat.of ℝ (ULift.{u} ℝ))).f k a) = _
  exact (ssetKronecker_ssetCochainPullback P.hom k f a).symm.trans
    (congrArg (fun g => ssetKronecker P.left k g a) hf)

end IndexTheory.DeRham
