import Continuation.DeterminantComparison.Topology.SmoothSingularCochains
import Continuation.DeterminantComparison.Topology.DeRhamClassLaws

/-! The original map on cohomology induced by an actual cochain map. -/
noncomputable section
open Manifold DifferentialGeometry CategoryTheory
open scoped Manifold ContDiff
namespace IndexTheory.DeRham

section DeRham

open DifferentialGeometry.DifferentialForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]

private theorem deRham_homologyι (k : ℕ)
    (α : (exteriorDerivativeLinearMap (IM := I) (M := M) k).ker) :
    (deRhamCochainComplex (IM := I) (M := M)).homologyι k
        (closedFormToDeRham k α) =
      (deRhamCochainComplex (IM := I) (M := M)).pOpcycles k (α : DifferentialForm I M k) := by
  let C := deRhamCochainComplex (IM := I) (M := M)
  let incl : ModuleCat.of ℝ (exteriorDerivativeLinearMap (IM := I) (M := M) k).ker ⟶
      C.X k := ModuleCat.ofHom (exteriorDerivativeLinearMap k).ker.subtype
  have hi : incl ≫ C.d k (k + 1) = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro β
    change C.d k (k + 1) (β : DifferentialForm I M k) = 0
    rw [deRhamCochainComplex_d]
    exact β.property
  have h : (C.liftCycles incl (k + 1) (by simp) hi) ≫
      C.homologyπ k ≫ C.homologyι k = incl ≫ C.pOpcycles k := by
    rw [HomologicalComplex.homology_π_ι, ← Category.assoc,
      HomologicalComplex.liftCycles_i]
  exact congrArg (fun f => f α) h

/-- In degree zero, a closed form with zero de Rham class is zero. -/
private theorem closedFormToDeRham_zero_eq_zero
    (α : (exteriorDerivativeLinearMap (IM := I) (M := M) 0).ker)
    (h : closedFormToDeRham 0 α = 0) : (α : DifferentialForm I M 0) = 0 := by
  let C := deRhamCochainComplex (IM := I) (M := M)
  have h' : closedFormToDeRham 0 α = closedFormToDeRham 0 0 := by
    rw [h, LinearMap.map_zero]
  have h1 : C.pOpcycles 0 (α : DifferentialForm I M 0) =
      C.pOpcycles 0 ((0 : (exteriorDerivativeLinearMap (IM := I) (M := M) 0).ker) :
        DifferentialForm I M 0) := by
    rw [← deRham_homologyι, ← deRham_homologyι, h']
  have h2 := (ShortComplex.moduleCat_pOpcycles_eq_iff (C.sc 0) _ _).1 h1
  change (α : DifferentialForm I M 0) - _ ∈
    (C.d ((ComplexShape.up ℕ).prev 0) 0).hom.range at h2
  rw [CochainComplex.prev_nat_zero, C.shape 0 0 (by simp), ModuleCat.hom_zero,
    LinearMap.range_zero] at h2
  have h3 : (α : DifferentialForm I M 0) -
      ((0 : (exteriorDerivativeLinearMap (IM := I) (M := M) 0).ker) :
        DifferentialForm I M 0) = 0 := h2
  rw [ZeroMemClass.coe_zero, sub_zero] at h3
  exact h3

/-- The cocycle map induced by a family of linear maps from forms to smooth cochains
commuting with the differentials: closed forms go to cocycles. -/
def deRhamCocycleMap (J : ∀ k, DifferentialForm I M k →ₗ[ℝ] SmoothCochain I M k)
    (hJ : ∀ k (η : DifferentialForm I M k),
      J (k + 1) (exteriorDerivative η) = smoothCoboundary k (J k η)) (k : ℕ) :
    (exteriorDerivativeLinearMap (IM := I) (M := M) k).ker →ₗ[ℝ]
      (smoothCoboundary (I := I) (M := M) k).ker :=
  ((J k).comp (exteriorDerivativeLinearMap (IM := I) (M := M) k).ker.subtype).codRestrict _
    fun α => by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply, ← hJ]
      have hα : exteriorDerivative (α : DifferentialForm I M k) = 0 := α.property
      rw [hα, map_zero]

theorem deRhamCocycleMap_apply (J : ∀ k, DifferentialForm I M k →ₗ[ℝ] SmoothCochain I M k)
    (hJ : ∀ k (η : DifferentialForm I M k),
      J (k + 1) (exteriorDerivative η) = smoothCoboundary k (J k η)) (k : ℕ)
    (α : (exteriorDerivativeLinearMap (IM := I) (M := M) k).ker) :
    (deRhamCocycleMap J hJ k α : SmoothCochain I M k) = J k α :=
  rfl

private theorem ker_closedFormToDeRham_le
    (J : ∀ k, DifferentialForm I M k →ₗ[ℝ] SmoothCochain I M k)
    (hJ : ∀ k (η : DifferentialForm I M k),
      J (k + 1) (exteriorDerivative η) = smoothCoboundary k (J k η)) (k : ℕ) :
    LinearMap.ker (closedFormToDeRham (I := I) (M := M) k) ≤
      LinearMap.ker (smoothCocycleClass k ∘ₗ deRhamCocycleMap J hJ k) := by
  intro α hα
  rw [LinearMap.mem_ker] at hα ⊢
  rw [LinearMap.comp_apply]
  cases k with
  | zero =>
    have hα0 : α = 0 := Subtype.ext (closedFormToDeRham_zero_eq_zero α hα)
    rw [hα0, map_zero, map_zero]
  | succ k =>
    obtain ⟨γ, hγ⟩ := (closedFormToDeRham_eq_iff k α 0).1 (by rw [hα, map_zero])
    rw [← map_zero (smoothCocycleClass (I := I) (M := M) (k + 1))]
    refine (smoothCocycleClass_eq_iff k _ 0).2 ⟨J k γ, ?_⟩
    rw [← hJ, hγ, deRhamCocycleMap_apply]
    simp

/-- The map from de Rham cohomology to smooth singular cohomology induced by a family of
linear maps `J k` from `k`-forms to smooth singular `k`-cochains commuting with the
differentials (in the intended application, integration over smooth simplices, where the
commutation is Stokes' theorem). -/
def deRhamToSmoothCohomology (J : ∀ k, DifferentialForm I M k →ₗ[ℝ] SmoothCochain I M k)
    (hJ : ∀ k (η : DifferentialForm I M k),
      J (k + 1) (exteriorDerivative η) = smoothCoboundary k (J k η)) (k : ℕ) :
    deRhamCohomology (IM := I) (M := M) k →ₗ[ℝ] smoothSingularCohomology I M k :=
  (LinearMap.ker (closedFormToDeRham (I := I) (M := M) k)).liftQ
      (smoothCocycleClass k ∘ₗ deRhamCocycleMap J hJ k) (ker_closedFormToDeRham_le J hJ k) ∘ₗ
    ((closedFormToDeRham k).quotKerEquivOfSurjective
      (closedFormToDeRham_surjective k)).symm.toLinearMap

/-- The defining property of the induced map: the de Rham class of a closed form `ω` goes to
the smooth singular class of the cocycle `J k ω`. -/
theorem deRhamToSmoothCohomology_closedFormToDeRham
    (J : ∀ k, DifferentialForm I M k →ₗ[ℝ] SmoothCochain I M k)
    (hJ : ∀ k (η : DifferentialForm I M k),
      J (k + 1) (exteriorDerivative η) = smoothCoboundary k (J k η)) (k : ℕ)
    (α : (exteriorDerivativeLinearMap (IM := I) (M := M) k).ker) :
    deRhamToSmoothCohomology J hJ k (closedFormToDeRham k α) =
      smoothCocycleClass k (deRhamCocycleMap J hJ k α) := by
  rw [deRhamToSmoothCohomology, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply, LinearMap.comp_apply]

/-- The defining property, stated for a form `η` with `dη = 0`: the de Rham class of `η` goes
to the smooth singular class of the cocycle `J k η`. -/
theorem deRhamToSmoothCohomology_mk
    (J : ∀ k, DifferentialForm I M k →ₗ[ℝ] SmoothCochain I M k)
    (hJ : ∀ k (η : DifferentialForm I M k),
      J (k + 1) (exteriorDerivative η) = smoothCoboundary k (J k η)) (k : ℕ)
    (η : DifferentialForm I M k) (hη : exteriorDerivative η = 0) :
    deRhamToSmoothCohomology J hJ k (closedFormToDeRham k ⟨η, LinearMap.mem_ker.2 hη⟩) =
      smoothCocycleClass k ⟨J k η, by rw [LinearMap.mem_ker, ← hJ, hη, map_zero]⟩ :=
  deRhamToSmoothCohomology_closedFormToDeRham J hJ k ⟨η, LinearMap.mem_ker.2 hη⟩

end DeRham

end IndexTheory.DeRham
