import IndexTheory.DeRham.SSetCupLaws

/-! # Pullback and Kronecker naturality for real simplicial cohomology -/

noncomputable section

open CategoryTheory
open scoped Simplicial

namespace IndexTheory.DeRham

universe u

variable {X Y Z : SSet.{u}}

/-- Pullback of real cochains by a simplicial map. -/
def ssetCochainPullback (φ : X ⟶ Y) (k : ℕ) :
    SSetCochain Y k →ₗ[ℝ] SSetCochain X k :=
  LinearMap.funLeft ℝ ℝ (φ.app _)

theorem ssetCochainPullback_apply (φ : X ⟶ Y) (k : ℕ)
    (f : SSetCochain Y k) (σ : X _⦋k⦌) :
    ssetCochainPullback φ k f σ = f (φ.app _ σ) := rfl

@[simp] theorem ssetCochainPullback_id (k : ℕ) (f : SSetCochain X k) :
    ssetCochainPullback (𝟙 X) k f = f := rfl

theorem ssetCochainPullback_comp (φ : X ⟶ Y) (ψ : Y ⟶ Z) (k : ℕ)
    (f : SSetCochain Z k) :
    ssetCochainPullback (φ ≫ ψ) k f =
      ssetCochainPullback φ k (ssetCochainPullback ψ k f) := rfl

@[simp] theorem ssetCochainPullback_one (φ : X ⟶ Y) :
    ssetCochainPullback φ 0 (ssetCochainOne Y) = ssetCochainOne X := rfl

theorem ssetCoboundary_ssetCochainPullback (φ : X ⟶ Y) (k : ℕ)
    (f : SSetCochain Y k) :
    ssetCoboundary X k (ssetCochainPullback φ k f) =
      ssetCochainPullback φ (k + 1) (ssetCoboundary Y k f) := by
  funext σ
  rw [ssetCoboundary_apply, ssetCochainPullback_apply, ssetCoboundary_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ssetCochainPullback_apply]
  have h : φ.app _ (X.δ i σ) = Y.δ i (φ.app _ σ) :=
    congrArg (fun g => g σ) (φ.naturality (SimplexCategory.δ i).op)
  rw [h]

theorem ssetSub_natural (φ : X ⟶ Y) {N : ℕ} (σ : X _⦋N⦌)
    (s a : ℕ) (h : s + a ≤ N) :
    φ.app _ (ssetSub σ s a h) = ssetSub (φ.app _ σ) s a h :=
  congrArg (fun g => g σ) (φ.naturality (SimplexCategory.subinterval s a h).op)

theorem ssetCupTo_ssetCochainPullback (φ : X ⟶ Y) (p q N : ℕ)
    (hN : p + q = N) (f : SSetCochain Y p) (g : SSetCochain Y q) :
    ssetCupTo N hN (ssetCochainPullback φ p f) (ssetCochainPullback φ q g) =
      ssetCochainPullback φ N (ssetCupTo N hN f g) := by
  funext σ
  simp only [ssetCupTo_apply, ssetCochainPullback_apply, ssetSub_natural]

/-- Pullback of cocycles by a simplicial map. -/
def ssetCocyclePullback (φ : X ⟶ Y) (k : ℕ) :
    (ssetCoboundary Y k).ker →ₗ[ℝ] (ssetCoboundary X k).ker :=
  (ssetCochainPullback φ k).restrict fun f hf => by
    rw [LinearMap.mem_ker] at hf ⊢
    rw [ssetCoboundary_ssetCochainPullback, hf, map_zero]

theorem ssetCocyclePullback_coe (φ : X ⟶ Y) (k : ℕ)
    (α : (ssetCoboundary Y k).ker) :
    (ssetCocyclePullback φ k α : SSetCochain X k) = ssetCochainPullback φ k α := rfl

private theorem ssetCocycleClass_pullback_eq_zero (φ : X ⟶ Y) (k : ℕ)
    (α : (ssetCoboundary Y k).ker) (hα : ssetCocycleClass k α = 0) :
    ssetCocycleClass k (ssetCocyclePullback φ k α) = 0 := by
  cases k with
  | zero =>
    have h0 : α = 0 := ssetCocycleClass_zero_injective (hα.trans (map_zero _).symm)
    rw [h0, map_zero, map_zero]
  | succ k =>
    obtain ⟨γ, hγ⟩ := (ssetCocycleClass_eq_iff k α 0).1 (by rw [hα, map_zero])
    have hα' : ssetCocyclePullback φ (k + 1) α =
        ⟨ssetCoboundary X k (ssetCochainPullback φ k γ),
          LinearMap.mem_ker.2 (ssetCoboundary_ssetCoboundary _ _)⟩ := by
      apply Subtype.ext
      rw [ssetCocyclePullback_coe]
      change _ = ssetCoboundary X k (ssetCochainPullback φ k γ)
      rw [ssetCoboundary_ssetCochainPullback, ← hγ, ZeroMemClass.coe_zero, sub_zero]
    rw [hα']
    exact ssetCocycleClass_coboundary k _

/-- The contravariant map on real simplicial cohomology induced by actual cochain pullback. -/
def ssetCohomologyPullback (φ : X ⟶ Y) (k : ℕ) :
    ssetCohomology Y k →ₗ[ℝ] ssetCohomology X k :=
  descSurjective (ssetCocycleClass k) (ssetCocycleClass_surjective k)
    ((ssetCocycleClass k).comp (ssetCocyclePullback φ k))
    (ssetCocycleClass_pullback_eq_zero φ k)

theorem ssetCohomologyPullback_ssetCocycleClass (φ : X ⟶ Y) (k : ℕ)
    (α : (ssetCoboundary Y k).ker) :
    ssetCohomologyPullback φ k (ssetCocycleClass k α) =
      ssetCocycleClass k (ssetCocyclePullback φ k α) := by
  rw [ssetCohomologyPullback, descSurjective_apply, LinearMap.comp_apply]

@[simp] theorem ssetCohomologyPullback_id (k : ℕ) (x : ssetCohomology X k) :
    ssetCohomologyPullback (𝟙 X) k x = x := by
  obtain ⟨α, rfl⟩ := ssetCocycleClass_surjective k x
  rw [ssetCohomologyPullback_ssetCocycleClass]
  exact congrArg (ssetCocycleClass k) (Subtype.ext rfl)

theorem ssetCohomologyPullback_comp (φ : X ⟶ Y) (ψ : Y ⟶ Z) (k : ℕ)
    (x : ssetCohomology Z k) :
    ssetCohomologyPullback (φ ≫ ψ) k x =
      ssetCohomologyPullback φ k (ssetCohomologyPullback ψ k x) := by
  obtain ⟨α, rfl⟩ := ssetCocycleClass_surjective k x
  rw [ssetCohomologyPullback_ssetCocycleClass, ssetCohomologyPullback_ssetCocycleClass,
    ssetCohomologyPullback_ssetCocycleClass]
  exact congrArg (ssetCocycleClass k) (Subtype.ext rfl)

theorem ssetCohomologyPullback_cup (φ : X ⟶ Y) (p q N : ℕ) (hN : p + q = N)
    (x : ssetCohomology Y p) (y : ssetCohomology Y q) :
    ssetCohomologyPullback φ N (ssetCohomologyCup Y p q N hN x y) =
      ssetCohomologyCup X p q N hN (ssetCohomologyPullback φ p x)
        (ssetCohomologyPullback φ q y) := by
  obtain ⟨α, rfl⟩ := ssetCocycleClass_surjective p x
  obtain ⟨β, rfl⟩ := ssetCocycleClass_surjective q y
  rw [ssetCohomologyCup_ssetCocycleClass, ssetCohomologyPullback_ssetCocycleClass,
    ssetCohomologyPullback_ssetCocycleClass, ssetCohomologyPullback_ssetCocycleClass,
    ssetCohomologyCup_ssetCocycleClass]
  congr 1
  apply Subtype.ext
  rw [ssetCocycleCup_coe, ssetCocyclePullback_coe, ssetCocyclePullback_coe,
    ssetCocyclePullback_coe, ssetCocycleCup_coe, ssetCupTo_ssetCochainPullback]

@[simp] theorem ssetCohomologyPullback_one (φ : X ⟶ Y) :
    ssetCohomologyPullback φ 0 (ssetCohomologyOne Y) = ssetCohomologyOne X := by
  rw [ssetCohomologyOne, ssetCohomologyPullback_ssetCocycleClass, ssetCohomologyOne]
  exact congrArg (ssetCocycleClass 0) (Subtype.ext rfl)

theorem ssetKronecker_ssetCochainPullback (φ : X ⟶ Y) (k : ℕ)
    (f : SSetCochain Y k) (c : (ssetChains X).X k) :
    ssetKronecker X k (ssetCochainPullback φ k f) c =
      ssetKronecker Y k f ((SSet.chainComplexMap φ (ModuleCat.of ℝ (ULift.{u} ℝ))).f k c) := by
  have h : ssetKronecker X k (ssetCochainPullback φ k f) =
      (ssetKronecker Y k f).comp
        ((SSet.chainComplexMap φ (ModuleCat.of ℝ (ULift.{u} ℝ))).f k).hom := by
    apply ssetChains_dual_ext
    intro σ a
    have hσ := congrArg (fun g => g (ULift.up a))
      (SSet.ι_chainComplexMap_f X Y φ (ModuleCat.of ℝ (ULift.{u} ℝ)) σ)
    change (SSet.chainComplexMap φ (ModuleCat.of ℝ (ULift.{u} ℝ))).f k
      (X.ιChainComplex (R := ModuleCat.of ℝ (ULift.{u} ℝ)) σ (ULift.up a)) =
      Y.ιChainComplex (R := ModuleCat.of ℝ (ULift.{u} ℝ)) (φ.app _ σ) (ULift.up a) at hσ
    rw [ssetKronecker_ι, LinearMap.comp_apply]
    change _ = ssetKronecker Y k f
      ((SSet.chainComplexMap φ (ModuleCat.of ℝ (ULift.{u} ℝ))).f k
        (X.ιChainComplex (R := ModuleCat.of ℝ (ULift.{u} ℝ)) σ (ULift.up a)))
    rw [hσ, ssetKronecker_ι, ssetCochainPullback_apply]
  exact LinearMap.congr_fun h c

theorem ssetChainComplexMap_mem_ssetCycles (φ : X ⟶ Y) (k : ℕ) (z : ssetCycles X k) :
    (SSet.chainComplexMap φ (ModuleCat.of ℝ (ULift.{u} ℝ))).f k z.1 ∈ ssetCycles Y k := by
  let F := SSet.chainComplexMap φ (ModuleCat.of ℝ (ULift.{u} ℝ))
  have h := congrArg (fun g => g.hom z.1) (F.comm k ((ComplexShape.down ℕ).next k))
  change (ssetChains Y).d k ((ComplexShape.down ℕ).next k) (F.f k z.1) =
    F.f _ ((ssetChains X).d k ((ComplexShape.down ℕ).next k) z.1) at h
  change (ssetChains Y).d k ((ComplexShape.down ℕ).next k) (F.f k z.1) = 0
  rw [h, z.2, map_zero]

theorem ssetHomologyMap_ssetCycleClass (φ : X ⟶ Y) (k : ℕ) (z : ssetCycles X k) :
    SSet.homologyMap φ (ModuleCat.of ℝ (ULift.{u} ℝ)) k (ssetCycleClass k z) =
      ssetCycleClass k ⟨(SSet.chainComplexMap φ (ModuleCat.of ℝ (ULift.{u} ℝ))).f k z.1,
        ssetChainComplexMap_mem_ssetCycles φ k z⟩ := by
  let F := SSet.chainComplexMap φ (ModuleCat.of ℝ (ULift.{u} ℝ))
  apply (ModuleCat.mono_iff_injective ((ssetChains Y).homologyι k)).mp inferInstance
  rw [ssetCycleClass_homologyι]
  have h := congrArg (fun g => g (ssetCycleClass k z))
    (HomologicalComplex.homologyι_naturality F k)
  change _ = (HomologicalComplex.opcyclesMap F k)
    ((ssetChains X).homologyι k (ssetCycleClass k z)) at h
  rw [ssetCycleClass_homologyι] at h
  refine h.trans ?_
  exact congrArg (fun g => g z.1) (HomologicalComplex.p_opcyclesMap F k)

/-- Evaluation is natural: pulling a cohomology class back is adjoint to pushing homology forward. -/
theorem ssetKroneckerPairing_ssetCohomologyPullback (φ : X ⟶ Y) (k : ℕ)
    (x : ssetCohomology Y k) (z : (ssetChains X).homology k) :
    ssetKroneckerPairing X k (ssetCohomologyPullback φ k x) z =
      ssetKroneckerPairing Y k x (SSet.homologyMap φ (ModuleCat.of ℝ (ULift.{u} ℝ)) k z) := by
  obtain ⟨α, rfl⟩ := ssetCocycleClass_surjective k x
  obtain ⟨c, rfl⟩ := ssetCycleClass_surjective k z
  rw [ssetCohomologyPullback_ssetCocycleClass, ssetHomologyMap_ssetCycleClass,
    ssetKroneckerPairing_apply, ssetKroneckerPairing_apply, ssetCocyclePullback_coe,
    ssetKronecker_ssetCochainPullback]

end IndexTheory.DeRham
