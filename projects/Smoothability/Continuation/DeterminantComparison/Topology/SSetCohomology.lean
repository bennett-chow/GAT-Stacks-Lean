import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Module.ULift
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Tactic

/-! Exact original coefficient-map producer slices; source-only stage, not compiled. -/

noncomputable section
open CategoryTheory
open scoped Simplicial
namespace IndexTheory.DeRham
universe u

section SSetCochains

variable (X : SSet.{u})

/-- Real simplicial `k`-cochains of a simplicial set: real functions on its `k`-simplices. -/
abbrev SSetCochain (k : ℕ) := X _⦋k⦌ → ℝ

/-- Mathlib's simplicial chain complex of `X` with real coefficients (lifted to the universe
of `X`). For `X = TopCat.toSSet.obj (TopCat.of M)` this is the singular chain complex. -/
abbrev ssetChains : ChainComplex (ModuleCat.{u} ℝ) ℕ :=
  X.chainComplex (ModuleCat.of ℝ (ULift.{u} ℝ))

/-- The coboundary `(δ f) σ = ∑ i, (-1)^i f (dᵢ σ)`. -/
def ssetCoboundary (k : ℕ) : SSetCochain X k →ₗ[ℝ] SSetCochain X (k + 1) where
  toFun f σ := ∑ i : Fin (k + 2), (-1 : ℝ) ^ (i : ℕ) * f (X.δ i σ)
  map_add' f g := by
    funext σ
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    funext σ
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

variable {X} in
theorem ssetCoboundary_apply (k : ℕ) (f : SSetCochain X k) (σ : X _⦋k + 1⦌) :
    ssetCoboundary X k f σ = ∑ i : Fin (k + 2), (-1 : ℝ) ^ (i : ℕ) * f (X.δ i σ) :=
  rfl

/-- Mathlib's real simplicial `k`-chains are the finitely supported real functions on
`k`-simplices. -/
def ssetChainRepr (k : ℕ) : (ssetChains X).X k ≃ₗ[ℝ] (X _⦋k⦌ →₀ ℝ) :=
  ((X.isColimitChainComplexXCofan (ModuleCat.of ℝ (ULift.{u} ℝ)) k).coconePointUniqueUpToIso
      (ModuleCat.finsuppCoconeIsColimit ℝ (ULift.{u} ℝ) (X _⦋k⦌))).toLinearEquiv.trans
    (Finsupp.mapRange.linearEquiv ULift.moduleEquiv)

variable {X} in
theorem ssetChainRepr_ι {k : ℕ} (σ : X _⦋k⦌) (a : ℝ) :
    ssetChainRepr X k (X.ιChainComplex (R := ModuleCat.of ℝ (ULift.{u} ℝ)) σ (ULift.up a)) =
      Finsupp.single σ a := by
  have h := CategoryTheory.Limits.IsColimit.comp_coconePointUniqueUpToIso_hom
    (X.isColimitChainComplexXCofan (ModuleCat.of ℝ (ULift.{u} ℝ)) k)
    (ModuleCat.finsuppCoconeIsColimit ℝ (ULift.{u} ℝ) (X _⦋k⦌)) ⟨σ⟩
  have he :
      ((X.isColimitChainComplexXCofan (ModuleCat.of ℝ (ULift.{u} ℝ)) k).coconePointUniqueUpToIso
      (ModuleCat.finsuppCoconeIsColimit ℝ (ULift.{u} ℝ) (X _⦋k⦌))).hom
        (X.ιChainComplex (R := ModuleCat.of ℝ (ULift.{u} ℝ)) σ (ULift.up a)) =
      Finsupp.single σ (ULift.up a) :=
    congrArg (fun f => f (ULift.up a)) h
  change Finsupp.mapRange ULift.down (by rfl) (((X.isColimitChainComplexXCofan
    (ModuleCat.of ℝ (ULift.{u} ℝ)) k).coconePointUniqueUpToIso
      (ModuleCat.finsuppCoconeIsColimit ℝ (ULift.{u} ℝ) (X _⦋k⦌))).hom
        (X.ιChainComplex (R := ModuleCat.of ℝ (ULift.{u} ℝ)) σ (ULift.up a))) = _
  rw [he, Finsupp.mapRange_single]

variable {X} in
theorem ssetChainRepr_symm_single {k : ℕ} (σ : X _⦋k⦌) (a : ℝ) :
    (ssetChainRepr X k).symm (Finsupp.single σ a) =
      X.ιChainComplex (R := ModuleCat.of ℝ (ULift.{u} ℝ)) σ (ULift.up a) := by
  rw [LinearEquiv.symm_apply_eq, ssetChainRepr_ι]

variable {X} in
/-- The boundary of a generator of Mathlib's simplicial chains. -/
theorem ssetChains_d_ι {k : ℕ} (σ : X _⦋k + 1⦌) (a : ℝ) :
    (ssetChains X).d (k + 1) k
        (X.ιChainComplex (R := ModuleCat.of ℝ (ULift.{u} ℝ)) σ (ULift.up a)) =
      ∑ i : Fin (k + 2), ((-1 : ℤ) ^ (i : ℕ)) •
        X.ιChainComplex (R := ModuleCat.of ℝ (ULift.{u} ℝ)) (X.δ i σ) (ULift.up a) := by
  let R := ModuleCat.of ℝ (ULift.{u} ℝ)
  let ev : (R ⟶ (ssetChains X).X k) →+ (ssetChains X).X k :=
    { toFun := fun f => f (ULift.up a)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have h := congrArg ev (X.ιChainComplex_d (R := R) σ)
  refine h.trans ?_
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  rfl

/-- **Kronecker evaluation**: cochains are exactly the linear functionals on Mathlib's
simplicial chains, `⟨f, ∑ aσ σ⟩ = ∑ aσ f σ`. -/
def ssetKronecker (k : ℕ) : SSetCochain X k ≃ₗ[ℝ] Module.Dual ℝ ((ssetChains X).X k) :=
  (Finsupp.llift ℝ ℝ ℝ (X _⦋k⦌)).trans
    ((ssetChainRepr X k).symm.arrowCongr (LinearEquiv.refl ℝ ℝ))

variable {X} in
theorem ssetKronecker_apply (k : ℕ) (f : SSetCochain X k) (c : (ssetChains X).X k) :
    ssetKronecker X k f c = (ssetChainRepr X k c).sum fun σ r => r * f σ := by
  simp only [ssetKronecker, LinearEquiv.trans_apply, LinearEquiv.arrowCongr_apply,
    LinearEquiv.symm_symm, LinearEquiv.refl_apply]
  rfl

variable {X} in
theorem ssetKronecker_ι (k : ℕ) (f : SSetCochain X k) (σ : X _⦋k⦌) (a : ℝ) :
    ssetKronecker X k f (X.ιChainComplex (R := ModuleCat.of ℝ (ULift.{u} ℝ)) σ (ULift.up a)) =
      a * f σ := by
  rw [ssetKronecker_apply, ssetChainRepr_ι, Finsupp.sum_single_index (zero_mul _)]

variable {X} in
/-- Two functionals on simplicial chains agree once they agree on all generators. -/
theorem ssetChains_dual_ext {k : ℕ} {φ ψ : Module.Dual ℝ ((ssetChains X).X k)}
    (h : ∀ (σ : X _⦋k⦌) (a : ℝ),
      φ (X.ιChainComplex (R := ModuleCat.of ℝ (ULift.{u} ℝ)) σ (ULift.up a)) =
        ψ (X.ιChainComplex (R := ModuleCat.of ℝ (ULift.{u} ℝ)) σ (ULift.up a))) : φ = ψ := by
  have h' : φ.comp (ssetChainRepr X k).symm.toLinearMap =
      ψ.comp (ssetChainRepr X k).symm.toLinearMap := by
    apply Finsupp.lhom_ext
    intro σ a
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      ssetChainRepr_symm_single]
    exact h σ a
  ext c
  have := LinearMap.congr_fun h' (ssetChainRepr X k c)
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    using this

variable {X} in
/-- Adjointness of coboundary and boundary: `⟨δ f, c⟩ = ⟨f, ∂ c⟩`. -/
theorem ssetKronecker_ssetCoboundary (k : ℕ) (f : SSetCochain X k)
    (c : (ssetChains X).X (k + 1)) :
    ssetKronecker X (k + 1) (ssetCoboundary X k f) c =
      ssetKronecker X k f ((ssetChains X).d (k + 1) k c) := by
  have h : ssetKronecker X (k + 1) (ssetCoboundary X k f) =
      (ssetKronecker X k f).comp ((ssetChains X).d (k + 1) k).hom := by
    apply ssetChains_dual_ext
    intro σ a
    rw [ssetKronecker_ι, LinearMap.comp_apply]
    change _ = ssetKronecker X k f ((ssetChains X).d (k + 1) k
      (X.ιChainComplex (R := ModuleCat.of ℝ (ULift.{u} ℝ)) σ (ULift.up a)))
    rw [ssetChains_d_ι, map_sum, ssetCoboundary_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, ssetKronecker_ι, zsmul_eq_mul]
    push_cast
    ring
  exact LinearMap.congr_fun h c

variable {X} in
theorem ssetChains_d_d (k : ℕ) (c : (ssetChains X).X (k + 2)) :
    (ssetChains X).d (k + 1) k ((ssetChains X).d (k + 2) (k + 1) c) = 0 := by
  have h := congrArg (fun φ => φ.hom c) ((ssetChains X).d_comp_d (k + 2) (k + 1) k)
  exact h

variable {X} in
/-- `δ ∘ δ = 0`, by duality from `∂ ∘ ∂ = 0`. -/
theorem ssetCoboundary_ssetCoboundary (k : ℕ) (f : SSetCochain X k) :
    ssetCoboundary X (k + 1) (ssetCoboundary X k f) = 0 := by
  apply (ssetKronecker X (k + 2)).injective
  ext c
  rw [ssetKronecker_ssetCoboundary, ssetKronecker_ssetCoboundary, ssetChains_d_d, map_zero,
    map_zero, LinearMap.zero_apply]

theorem ssetCoboundary_comp_ssetCoboundary (k : ℕ) :
    ssetCoboundary X (k + 1) ∘ₗ ssetCoboundary X k = 0 :=
  LinearMap.ext fun f => ssetCoboundary_ssetCoboundary k f

/-- The real cochain complex of a simplicial set. -/
def ssetCochainComplex : CochainComplex (ModuleCat ℝ) ℕ :=
  CochainComplex.of (fun k => ModuleCat.of ℝ (SSetCochain X k))
    (fun k => ModuleCat.ofHom (ssetCoboundary X k))
    (fun k => by
      change ModuleCat.ofHom (ssetCoboundary X k) ≫ ModuleCat.ofHom (ssetCoboundary X (k + 1)) = 0
      rw [← ModuleCat.ofHom_comp, ssetCoboundary_comp_ssetCoboundary, ModuleCat.ofHom_zero])

theorem ssetCochainComplex_d (k : ℕ) :
    (ssetCochainComplex X).d k (k + 1) = ModuleCat.ofHom (ssetCoboundary X k) :=
  CochainComplex.of_d (X := fun k => ModuleCat.of ℝ (SSetCochain X k))
    (d := fun k => ModuleCat.ofHom (ssetCoboundary X k)) k

/-- Real cohomology of a simplicial set in degree `k`. -/
def ssetCohomology (k : ℕ) : ModuleCat ℝ :=
  (ssetCochainComplex X).homology k

variable {X}

/-- The cohomology class of a cocycle. -/
def ssetCocycleClass (k : ℕ) :
    (ssetCoboundary X k).ker →ₗ[ℝ] ssetCohomology X k := by
  let C := ssetCochainComplex X
  let incl : ModuleCat.of ℝ (ssetCoboundary X k).ker ⟶ C.X k :=
    ModuleCat.ofHom (ssetCoboundary X k).ker.subtype
  have hi : incl ≫ C.d k (k + 1) = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro α
    change C.d k (k + 1) (α : SSetCochain X k) = 0
    rw [ssetCochainComplex_d]
    exact α.property
  exact ((C.liftCycles incl (k + 1) (by simp) hi) ≫ C.homologyπ k).hom

theorem ssetCocycleClass_homologyι (k : ℕ) (α : (ssetCoboundary X k).ker) :
    (ssetCochainComplex X).homologyι k (ssetCocycleClass k α) =
      (ssetCochainComplex X).pOpcycles k (α : SSetCochain X k) := by
  let C := ssetCochainComplex X
  let incl : ModuleCat.of ℝ (ssetCoboundary X k).ker ⟶ C.X k :=
    ModuleCat.ofHom (ssetCoboundary X k).ker.subtype
  have hi : incl ≫ C.d k (k + 1) = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro β
    change C.d k (k + 1) (β : SSetCochain X k) = 0
    rw [ssetCochainComplex_d]
    exact β.property
  have h : (C.liftCycles incl (k + 1) (by simp) hi) ≫
      C.homologyπ k ≫ C.homologyι k = incl ≫ C.pOpcycles k := by
    rw [HomologicalComplex.homology_π_ι, ← Category.assoc,
      HomologicalComplex.liftCycles_i]
  exact congrArg (fun f => f α) h

/-- Every cohomology class is the class of a cocycle. -/
theorem ssetCocycleClass_surjective (k : ℕ) :
    Function.Surjective (ssetCocycleClass (X := X) k) := by
  let C := ssetCochainComplex X
  intro η
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ k)).mp inferInstance η
  have hd : C.iCycles k z ∈ (ssetCoboundary X k).ker := by
    have h := congrArg (fun f => f z) (C.iCycles_d k (k + 1))
    rw [ssetCochainComplex_d] at h
    exact h
  refine ⟨⟨C.iCycles k z, hd⟩, ?_⟩
  apply (ModuleCat.mono_iff_injective (C.homologyι k)).mp inferInstance
  rw [ssetCocycleClass_homologyι, ← hz]
  exact (congrArg (fun f => f z) (C.homology_π_ι k)).symm

/-- In positive degree, two cocycles have the same class iff they differ by a coboundary. -/
theorem ssetCocycleClass_eq_iff (k : ℕ) (α β : (ssetCoboundary X (k + 1)).ker) :
    ssetCocycleClass (k + 1) α = ssetCocycleClass (k + 1) β ↔
      ∃ γ : SSetCochain X k,
        (α : SSetCochain X (k + 1)) - β = ssetCoboundary X k γ := by
  let C := ssetCochainComplex X
  have hinj : Function.Injective (C.homologyι (k + 1)) :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  refine hinj.eq_iff.symm.trans ?_
  rw [ssetCocycleClass_homologyι, ssetCocycleClass_homologyι]
  change (C.sc (k + 1)).pOpcycles (α : SSetCochain X (k + 1)) =
    (C.sc (k + 1)).pOpcycles (β : SSetCochain X (k + 1)) ↔ _
  refine (ShortComplex.moduleCat_pOpcycles_eq_iff (C.sc (k + 1)) _ _).trans ?_
  change (α : SSetCochain X (k + 1)) - β ∈
    (C.d ((ComplexShape.up ℕ).prev (k + 1)) (k + 1)).hom.range ↔ _
  rw [CochainComplex.prev_nat_succ, ssetCochainComplex_d]
  exact ⟨fun ⟨γ, hγ⟩ => ⟨γ, hγ.symm⟩, fun ⟨γ, hγ⟩ => ⟨γ, hγ.symm⟩⟩

/-- The class of a coboundary vanishes. -/
theorem ssetCocycleClass_coboundary (k : ℕ) (γ : SSetCochain X k) :
    ssetCocycleClass (k + 1)
      ⟨ssetCoboundary X k γ, LinearMap.mem_ker.2 (ssetCoboundary_ssetCoboundary k γ)⟩ = 0 := by
  rw [← map_zero (ssetCocycleClass (X := X) (k + 1)), ssetCocycleClass_eq_iff]
  exact ⟨γ, by simp⟩

/-- In degree `0` a cocycle is determined by its class. -/
theorem ssetCocycleClass_zero_injective :
    Function.Injective (ssetCocycleClass (X := X) 0) := by
  intro α β hαβ
  let C := ssetCochainComplex X
  have h := congrArg (C.homologyι 0) hαβ
  rw [ssetCocycleClass_homologyι, ssetCocycleClass_homologyι] at h
  change (C.sc 0).pOpcycles (α : SSetCochain X 0) =
    (C.sc 0).pOpcycles (β : SSetCochain X 0) at h
  have h' : (α : SSetCochain X 0) - β ∈
      (C.d ((ComplexShape.up ℕ).prev 0) 0).hom.range :=
    (ShortComplex.moduleCat_pOpcycles_eq_iff (C.sc 0) _ _).mp h
  rw [CochainComplex.prev_nat_zero, C.shape 0 0 (by simp), ModuleCat.hom_zero,
    LinearMap.range_zero] at h'
  exact Subtype.ext (sub_eq_zero.mp ((Submodule.mem_bot ℝ).mp h'))

end SSetCochains

end IndexTheory.DeRham
