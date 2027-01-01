import DifferentialGeometry.Tensor.Exterior.Cochain
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # Classes of closed forms in the existing de Rham cohomology -/
noncomputable section
open Manifold DifferentialGeometry CategoryTheory
open DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff

namespace DifferentialGeometry.DifferentialForm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]

/-- The cohomology class of an actual closed smooth form in the existing de Rham complex. -/
def closedFormToDeRham (k : ℕ) :
    (exteriorDerivativeLinearMap (IM := I) (M := M) k).ker →ₗ[ℝ]
      deRhamCohomology (IM := I) (M := M) k := by
  let C := deRhamCochainComplex (IM := I) (M := M)
  let incl : ModuleCat.of ℝ (exteriorDerivativeLinearMap (IM := I) (M := M) k).ker ⟶
      C.X k := ModuleCat.ofHom (exteriorDerivativeLinearMap k).ker.subtype
  have hi : incl ≫ C.d k (k + 1) = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro α
    change C.d k (k + 1) (α : DifferentialForm I M k) = 0
    rw [deRhamCochainComplex_d]
    exact α.property
  exact ((C.liftCycles incl (k + 1) (by simp) hi) ≫ C.homologyπ k).hom

private theorem closedFormToDeRham_homologyι (k : ℕ)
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

/-- Every class of the existing de Rham cohomology has an actual closed smooth representative. -/
theorem closedFormToDeRham_surjective (k : ℕ) :
    Function.Surjective (closedFormToDeRham (I := I) (M := M) k) := by
  let C := deRhamCochainComplex (IM := I) (M := M)
  intro η
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ k)).mp inferInstance η
  have hd : C.iCycles k z ∈ (exteriorDerivativeLinearMap (IM := I) (M := M) k).ker := by
    have h := congrArg (fun f => f z) (C.iCycles_d k (k + 1))
    rw [deRhamCochainComplex_d] at h
    exact h
  refine ⟨⟨C.iCycles k z, hd⟩, ?_⟩
  apply (ModuleCat.mono_iff_injective (C.homologyι k)).mp inferInstance
  rw [closedFormToDeRham_homologyι, ← hz]
  exact (congrArg (fun f => f z) (C.homology_π_ι k)).symm

/-- In positive degree, two closed forms have the same existing de Rham class
exactly when their difference is the exterior derivative of a smooth form. -/
theorem closedFormToDeRham_eq_iff (k : ℕ)
    (α β : (exteriorDerivativeLinearMap (IM := I) (M := M) (k + 1)).ker) :
    closedFormToDeRham (k + 1) α = closedFormToDeRham (k + 1) β ↔
      ∃ γ : DifferentialForm I M k,
        exteriorDerivative γ = (α : DifferentialForm I M (k + 1)) - β := by
  let C := deRhamCochainComplex (IM := I) (M := M)
  have hinj : Function.Injective (C.homologyι (k + 1)) :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  refine hinj.eq_iff.symm.trans ?_
  rw [closedFormToDeRham_homologyι, closedFormToDeRham_homologyι]
  change (C.sc (k + 1)).pOpcycles (α : DifferentialForm I M (k + 1)) =
    (C.sc (k + 1)).pOpcycles (β : DifferentialForm I M (k + 1)) ↔ _
  refine (ShortComplex.moduleCat_pOpcycles_eq_iff (C.sc (k + 1))
    (α : DifferentialForm I M (k + 1)) (β : DifferentialForm I M (k + 1))).trans ?_
  change (α : DifferentialForm I M (k + 1)) - β ∈
    (C.d ((ComplexShape.up ℕ).prev (k + 1)) (k + 1)).hom.range ↔ _
  rw [CochainComplex.prev_nat_succ, deRhamCochainComplex_d]
  rfl

end DifferentialGeometry.DifferentialForm
