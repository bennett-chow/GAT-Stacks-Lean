import IndexTheory.DeRham.SSetRelativeCohomology

/-! # Evaluation of real relative cochains on relative simplicial chains

The relative chains here are Mathlib's canonical cokernel for a pair of simplicial sets.
Evaluation identifies the cochains vanishing on the subspace with their real linear dual.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace IndexTheory.DeRham

universe u

variable (P : SSetPair.{u})

private def liftedAbsoluteEvaluation (k : ℕ) (f : ssetRelativeCochains P k) :
    (ssetChains P.right).X k ⟶ ModuleCat.of ℝ (ULift.{u} ℝ) :=
  ModuleCat.ofHom (((ULift.moduleEquiv : ULift.{u} ℝ ≃ₗ[ℝ] ℝ).symm.toLinearMap).comp
    (ssetKronecker P.right k f.val))

private theorem liftedAbsoluteEvaluation_condition (k : ℕ) (f : ssetRelativeCochains P k) :
    (SSet.chainComplexMap P.hom (ModuleCat.of ℝ (ULift.{u} ℝ))).f k ≫
      liftedAbsoluteEvaluation P k f = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  apply ULift.ext
  change ssetKronecker P.right k f.val
    ((SSet.chainComplexMap P.hom (ModuleCat.of ℝ (ULift.{u} ℝ))).f k c) = 0
  rw [← ssetKronecker_ssetCochainPullback, f.property, map_zero]
  rfl

private def relativeEvaluation (k : ℕ) (f : ssetRelativeCochains P k) :
    Module.Dual ℝ ((P.chainComplex (ModuleCat.of ℝ (ULift.{u} ℝ))).X k) :=
  (ULift.moduleEquiv : ULift.{u} ℝ ≃ₗ[ℝ] ℝ).toLinearMap.comp
    (CokernelCofork.IsColimit.desc'
      (P.isColimitCokernelCoforkChainComplexX (ModuleCat.of ℝ (ULift.{u} ℝ)) k)
      (liftedAbsoluteEvaluation P k f) (liftedAbsoluteEvaluation_condition P k f)).1.hom

private theorem relativeEvaluation_projection (k : ℕ) (f : ssetRelativeCochains P k)
    (c : (ssetChains P.right).X k) :
    relativeEvaluation P k f ((P.chainComplexπ (ModuleCat.of ℝ (ULift.{u} ℝ))).f k c) =
      ssetKronecker P.right k f.val c := by
  exact congrArg (fun g => (g.hom c).down)
    (CokernelCofork.IsColimit.desc'
      (P.isColimitCokernelCoforkChainComplexX (ModuleCat.of ℝ (ULift.{u} ℝ)) k)
      (liftedAbsoluteEvaluation P k f) (liftedAbsoluteEvaluation_condition P k f)).2

/-- Evaluation of relative real cochains on the canonical relative simplicial chains. -/
def ssetRelativeKronecker (k : ℕ) :
    ssetRelativeCochains P k →ₗ[ℝ]
      Module.Dual ℝ ((P.chainComplex (ModuleCat.of ℝ (ULift.{u} ℝ))).X k) where
  toFun := relativeEvaluation P k
  map_add' f g := by
    apply LinearMap.ext
    intro c
    obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective
      ((P.chainComplexπ (ModuleCat.of ℝ (ULift.{u} ℝ))).f k)).mp inferInstance c
    simp only [LinearMap.add_apply, relativeEvaluation_projection, Submodule.coe_add,
      map_add]
  map_smul' a f := by
    apply LinearMap.ext
    intro c
    obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective
      ((P.chainComplexπ (ModuleCat.of ℝ (ULift.{u} ℝ))).f k)).mp inferInstance c
    simp only [LinearMap.smul_apply, relativeEvaluation_projection, Submodule.coe_smul,
      map_smul, RingHom.id_apply]

/-- Relative evaluation is the descent of ordinary cochain evaluation. -/
theorem ssetRelativeKronecker_projection (k : ℕ) (f : ssetRelativeCochains P k)
    (c : (ssetChains P.right).X k) :
    ssetRelativeKronecker P k f
        ((P.chainComplexπ (ModuleCat.of ℝ (ULift.{u} ℝ))).f k c) =
      ssetKronecker P.right k f c :=
  relativeEvaluation_projection P k f c

theorem ssetRelativeKronecker_injective (k : ℕ) :
    Function.Injective (ssetRelativeKronecker P k) := by
  intro f g h
  apply Subtype.ext
  apply (ssetKronecker P.right k).injective
  apply LinearMap.ext
  intro c
  exact (ssetRelativeKronecker_projection P k f c).symm.trans
    ((LinearMap.congr_fun h
      ((P.chainComplexπ (ModuleCat.of ℝ (ULift.{u} ℝ))).f k c)).trans
      (ssetRelativeKronecker_projection P k g c))

theorem ssetRelativeKronecker_surjective (k : ℕ) :
    Function.Surjective (ssetRelativeKronecker P k) := by
  intro L
  let π := ((P.chainComplexπ (ModuleCat.of ℝ (ULift.{u} ℝ))).f k).hom
  let f := (ssetKronecker P.right k).symm (L.comp π)
  have hf : f ∈ ssetRelativeCochains P k := by
    change ssetCochainPullback P.hom k f = 0
    apply (ssetKronecker P.left k).injective
    apply LinearMap.ext
    intro c
    rw [map_zero, LinearMap.zero_apply, ssetKronecker_ssetCochainPullback]
    change (ssetKronecker P.right k) ((ssetKronecker P.right k).symm (L.comp π)) _ = 0
    rw [LinearEquiv.apply_symm_apply, LinearMap.comp_apply]
    have hc := congrArg (fun g => g.hom c)
      (P.chainComplex_condition_f (ModuleCat.of ℝ (ULift.{u} ℝ)) k)
    change π ((SSet.chainComplexMap P.hom (ModuleCat.of ℝ (ULift.{u} ℝ))).f k c) = 0 at hc
    rw [hc, map_zero]
  refine ⟨⟨f, hf⟩, ?_⟩
  apply LinearMap.ext
  intro c
  obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective
    ((P.chainComplexπ (ModuleCat.of ℝ (ULift.{u} ℝ))).f k)).mp inferInstance c
  rw [ssetRelativeKronecker_projection]
  exact LinearMap.congr_fun ((ssetKronecker P.right k).apply_symm_apply (L.comp π)) x

/-- Relative real simplicial cochains are the linear dual of relative simplicial chains. -/
def ssetRelativeKroneckerEquiv (k : ℕ) :
    ssetRelativeCochains P k ≃ₗ[ℝ]
      Module.Dual ℝ ((P.chainComplex (ModuleCat.of ℝ (ULift.{u} ℝ))).X k) :=
  LinearEquiv.ofBijective (ssetRelativeKronecker P k)
    ⟨ssetRelativeKronecker_injective P k, ssetRelativeKronecker_surjective P k⟩

@[simp] theorem ssetRelativeKroneckerEquiv_apply (k : ℕ) (f : ssetRelativeCochains P k) :
    ssetRelativeKroneckerEquiv P k f = ssetRelativeKronecker P k f := rfl

@[simp] theorem ssetRelativeKronecker_symm (k : ℕ)
    (f : Module.Dual ℝ ((P.chainComplex (ModuleCat.of ℝ (ULift.{u} ℝ))).X k)) :
    ssetRelativeKronecker P k ((ssetRelativeKroneckerEquiv P k).symm f) = f :=
  (ssetRelativeKroneckerEquiv P k).apply_symm_apply f

/-- Relative coboundary is adjoint to the actual relative chain differential. -/
theorem ssetRelativeKronecker_coboundary (k : ℕ) (f : ssetRelativeCochains P k)
    (c : (P.chainComplex (ModuleCat.of ℝ (ULift.{u} ℝ))).X (k + 1)) :
    ssetRelativeKronecker P (k + 1) (ssetRelativeCoboundary P k f) c =
      ssetRelativeKronecker P k f
        ((P.chainComplex (ModuleCat.of ℝ (ULift.{u} ℝ))).d (k + 1) k c) := by
  obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective
    ((P.chainComplexπ (ModuleCat.of ℝ (ULift.{u} ℝ))).f (k + 1))).mp inferInstance c
  have h := congrArg (fun g => g.hom x)
    ((P.chainComplexπ (ModuleCat.of ℝ (ULift.{u} ℝ))).comm (k + 1) k)
  change (P.chainComplex (ModuleCat.of ℝ (ULift.{u} ℝ))).d (k + 1) k
      ((P.chainComplexπ (ModuleCat.of ℝ (ULift.{u} ℝ))).f (k + 1) x) =
    (P.chainComplexπ (ModuleCat.of ℝ (ULift.{u} ℝ))).f k
      ((ssetChains P.right).d (k + 1) k x) at h
  rw [h, ssetRelativeKronecker_projection, ssetRelativeKronecker_projection]
  exact ssetKronecker_ssetCoboundary k f.val x

private def relativeCocycleEvaluation (k : ℕ) :
    (ssetRelativeCoboundary P k).ker →ₗ[ℝ]
      Module.Dual ℝ (complexCycles (P.chainComplex (ModuleCat.of ℝ (ULift.{u} ℝ))) k) :=
  ((ssetRelativeKronecker P k).comp (ssetRelativeCoboundary P k).ker.subtype).compl₂
    (complexCycles (P.chainComplex (ModuleCat.of ℝ (ULift.{u} ℝ))) k).subtype

private theorem relativeCocycleEvaluation_eq_zero (k : ℕ)
    (f : (ssetRelativeCoboundary P k).ker)
    (z : complexCycles (P.chainComplex (ModuleCat.of ℝ (ULift.{u} ℝ))) k)
    (hz : complexCycleClass _ k z = 0) : relativeCocycleEvaluation P k f z = 0 := by
  obtain ⟨x, hx⟩ := (complexCycleClass_eq_zero_iff _ k z).mp hz
  change ssetRelativeKronecker P k f.val z.val = 0
  rw [← hx, ← ssetRelativeKronecker_coboundary, f.property, map_zero, LinearMap.zero_apply]

private def relativeCocycleHomology (k : ℕ) (f : (ssetRelativeCoboundary P k).ker) :
    Module.Dual ℝ (P.homology (C := ModuleCat.{u} ℝ) (ModuleCat.of ℝ (ULift.{u} ℝ)) k) :=
  descSurjective (complexCycleClass _ k) (complexCycleClass_surjective _ k)
    (relativeCocycleEvaluation P k f) (relativeCocycleEvaluation_eq_zero P k f)

private theorem relativeCocycleHomology_apply (k : ℕ)
    (f : (ssetRelativeCoboundary P k).ker)
    (z : complexCycles (P.chainComplex (ModuleCat.of ℝ (ULift.{u} ℝ))) k) :
    relativeCocycleHomology P k f (complexCycleClass _ k z) =
      ssetRelativeKronecker P k f.val z.val := by
  rw [relativeCocycleHomology, descSurjective_apply]
  rfl

private def relativeCocycleHomologyLinear (k : ℕ) :
    (ssetRelativeCoboundary P k).ker →ₗ[ℝ]
      Module.Dual ℝ (P.homology (C := ModuleCat.{u} ℝ) (ModuleCat.of ℝ (ULift.{u} ℝ)) k) where
  toFun := relativeCocycleHomology P k
  map_add' f g := by
    apply LinearMap.ext
    intro h
    obtain ⟨z, rfl⟩ := complexCycleClass_surjective _ k h
    rw [LinearMap.add_apply, relativeCocycleHomology_apply, relativeCocycleHomology_apply,
      relativeCocycleHomology_apply, Submodule.coe_add, map_add, LinearMap.add_apply]
  map_smul' a f := by
    apply LinearMap.ext
    intro h
    obtain ⟨z, rfl⟩ := complexCycleClass_surjective _ k h
    rw [LinearMap.smul_apply, relativeCocycleHomology_apply, relativeCocycleHomology_apply,
      Submodule.coe_smul, map_smul, LinearMap.smul_apply, RingHom.id_apply]

private theorem relativeCocycleHomologyLinear_eq_zero (k : ℕ)
    (f : (ssetRelativeCoboundary P k).ker) (hf : ssetRelativeCocycleClass P k f = 0) :
    relativeCocycleHomologyLinear P k f = 0 := by
  apply LinearMap.ext
  intro h
  obtain ⟨z, rfl⟩ := complexCycleClass_surjective _ k h
  rw [LinearMap.zero_apply]
  change relativeCocycleHomology P k f _ = 0
  rw [relativeCocycleHomology_apply]
  cases k with
  | zero =>
    have h0 : f = 0 := ssetRelativeCocycleClass_zero_injective P
      (hf.trans (map_zero _).symm)
    rw [h0, ZeroMemClass.coe_zero, map_zero, LinearMap.zero_apply]
  | succ j =>
    obtain ⟨g, hg⟩ := (ssetRelativeCocycleClass_eq_zero_iff_succ P j f).mp hf
    rw [← hg, ssetRelativeKronecker_coboundary, (mem_complexCycles_succ _).mp z.property, map_zero]

/-- Evaluation of real relative cohomology on the canonical relative homology of a simplicial pair. -/
def ssetRelativeKroneckerPairing (k : ℕ) :
    ssetRelativeCohomology P k →ₗ[ℝ]
      Module.Dual ℝ (P.homology (C := ModuleCat.{u} ℝ) (ModuleCat.of ℝ (ULift.{u} ℝ)) k) :=
  descSurjective (A := (ssetRelativeCoboundary P k).ker)
    (B := ssetRelativeCohomology P k)
    (C := Module.Dual ℝ (P.homology (C := ModuleCat.{u} ℝ)
      (ModuleCat.of ℝ (ULift.{u} ℝ)) k))
    (ssetRelativeCocycleClass P k) (ssetRelativeCocycleClass_surjective P k)
    (relativeCocycleHomologyLinear P k) (relativeCocycleHomologyLinear_eq_zero P k)

theorem ssetRelativeKroneckerPairing_apply (k : ℕ)
    (f : (ssetRelativeCoboundary P k).ker)
    (z : complexCycles (P.chainComplex (ModuleCat.of ℝ (ULift.{u} ℝ))) k) :
    ssetRelativeKroneckerPairing P k (ssetRelativeCocycleClass P k f)
        (complexCycleClass _ k z) = ssetRelativeKronecker P k f.val z.val := by
  rw [ssetRelativeKroneckerPairing, descSurjective_apply]
  exact relativeCocycleHomology_apply P k f z

theorem ssetRelativeKroneckerPairing_injective (k : ℕ) :
    Function.Injective (ssetRelativeKroneckerPairing P k) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨f, rfl⟩ := ssetRelativeCocycleClass_surjective P k x
  have hf : ∀ z : complexCycles (P.chainComplex (ModuleCat.of ℝ (ULift.{u} ℝ))) k,
      ssetRelativeKronecker P k f.val z.val = 0 := by
    intro z
    have h := LinearMap.congr_fun hx (complexCycleClass _ k z)
    rw [ssetRelativeKroneckerPairing_apply, LinearMap.zero_apply] at h
    exact h
  cases k with
  | zero =>
    have hf0 : f.val = 0 := ssetRelativeKronecker_injective P 0 (LinearMap.ext fun z => by
      rw [map_zero, LinearMap.zero_apply]
      exact hf ⟨z, by rw [complexCycles_zero]; exact Submodule.mem_top⟩)
    have h0 : f = 0 := Subtype.ext hf0
    rw [h0, map_zero]
  | succ j =>
    let D := ((P.chainComplex (ModuleCat.of ℝ (ULift.{u} ℝ))).d (j + 1) j).hom
    have hker : LinearMap.ker D ≤ LinearMap.ker (ssetRelativeKronecker P (j + 1) f.val) :=
      fun z hz => LinearMap.mem_ker.mpr
        (hf ⟨z, (mem_complexCycles_succ _).mpr (LinearMap.mem_ker.mp hz)⟩)
    let L : LinearMap.range D →ₗ[ℝ] ℝ :=
      (D.ker.liftQ (ssetRelativeKronecker P (j + 1) f.val) hker).comp
        D.quotKerEquivRange.symm.toLinearMap
    obtain ⟨G, hG⟩ := LinearMap.exists_extend L
    obtain ⟨g, rfl⟩ := ssetRelativeKronecker_surjective P j G
    have hg : ssetRelativeCoboundary P j g = f.val := by
      apply ssetRelativeKronecker_injective P (j + 1)
      apply LinearMap.ext
      intro z
      rw [ssetRelativeKronecker_coboundary]
      have h := LinearMap.congr_fun hG ⟨D z, LinearMap.mem_range_self D z⟩
      rw [LinearMap.comp_apply] at h
      refine h.trans ?_
      simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply]
    exact (ssetRelativeCocycleClass_eq_zero_iff_succ P j f).mpr ⟨g, hg⟩

theorem ssetRelativeKroneckerPairing_surjective (k : ℕ) :
    Function.Surjective (ssetRelativeKroneckerPairing P k) := by
  intro φ
  obtain ⟨G, hG⟩ := LinearMap.exists_extend (φ.comp (complexCycleClass _ k))
  obtain ⟨g, rfl⟩ := ssetRelativeKronecker_surjective P k G
  have hg : ssetRelativeCoboundary P k g = 0 := by
    apply ssetRelativeKronecker_injective P (k + 1)
    apply LinearMap.ext
    intro z
    rw [ssetRelativeKronecker_coboundary, map_zero, LinearMap.zero_apply]
    have h := LinearMap.congr_fun hG
      ⟨(P.chainComplex (ModuleCat.of ℝ (ULift.{u} ℝ))).d (k + 1) k z,
        d_mem_complexCycles _ k z⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply] at h
    have h0 : complexCycleClass _ k
        ⟨(P.chainComplex (ModuleCat.of ℝ (ULift.{u} ℝ))).d (k + 1) k z,
          d_mem_complexCycles _ k z⟩ = 0 :=
      (complexCycleClass_eq_zero_iff _ k _).mpr (LinearMap.mem_range_self _ z)
    rw [h0, map_zero] at h
    exact h
  refine ⟨ssetRelativeCocycleClass P k ⟨g, hg⟩, LinearMap.ext fun h => ?_⟩
  obtain ⟨z, rfl⟩ := complexCycleClass_surjective _ k h
  rw [ssetRelativeKroneckerPairing_apply]
  exact LinearMap.congr_fun hG z

/-- The universal coefficient isomorphism over the reals for arbitrary simplicial pairs. -/
def ssetRelativeKroneckerPairingEquiv (k : ℕ) :
    ssetRelativeCohomology P k ≃ₗ[ℝ]
      Module.Dual ℝ (P.homology (C := ModuleCat.{u} ℝ) (ModuleCat.of ℝ (ULift.{u} ℝ)) k) :=
  LinearEquiv.ofBijective (ssetRelativeKroneckerPairing P k)
    ⟨ssetRelativeKroneckerPairing_injective P k, ssetRelativeKroneckerPairing_surjective P k⟩

@[simp] theorem ssetRelativeKroneckerPairingEquiv_apply (k : ℕ)
    (α : ssetRelativeCohomology P k) :
    ssetRelativeKroneckerPairingEquiv P k α = ssetRelativeKroneckerPairing P k α := rfl

@[simp] theorem ssetRelativeKroneckerPairing_symm (k : ℕ)
    (f : Module.Dual ℝ (P.homology (C := ModuleCat.{u} ℝ) (ModuleCat.of ℝ (ULift.{u} ℝ)) k)) :
    ssetRelativeKroneckerPairing P k ((ssetRelativeKroneckerPairingEquiv P k).symm f) = f :=
  (ssetRelativeKroneckerPairingEquiv P k).apply_symm_apply f

/-- Forgetting relative cohomology is adjoint to projection to relative homology. -/
theorem ssetRelativeKroneckerPairing_projection (k : ℕ)
    (α : ssetRelativeCohomology P k) (z : (ssetChains P.right).homology k) :
    ssetKroneckerPairing P.right k (ssetRelativeToAbsoluteCohomology P k α) z =
      ssetRelativeKroneckerPairing P k α
        (P.homologyπ (C := ModuleCat.{u} ℝ) (ModuleCat.of ℝ (ULift.{u} ℝ)) k z) := by
  obtain ⟨f, rfl⟩ := ssetRelativeCocycleClass_surjective P k α
  obtain ⟨c, rfl⟩ := ssetCycleClass_surjective k z
  rw [ssetRelativeToAbsoluteCohomology_class, ssetKroneckerPairing_apply]
  have hc := homologyMap_complexCycleClass
    (P.chainComplexπ (ModuleCat.of ℝ (ULift.{u} ℝ))) k
    (show complexCycles (ssetChains P.right) k from c)
  change P.homologyπ (C := ModuleCat.{u} ℝ) (ModuleCat.of ℝ (ULift.{u} ℝ)) k (ssetCycleClass k c) = _ at hc
  rw [hc, ssetRelativeKroneckerPairing_apply, ssetRelativeKronecker_projection]
  rfl

end IndexTheory.DeRham
