/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors

Adapted from the source recorded in source-provenance.json for the isolated
Lean 4.36 integration. The original producer file is unchanged.
-/
module

public import IndexTheory.Donaldson.IntegralEvaluation
public import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# Symmetry of the actual four-dimensional integral intersection form

We use only the degree-(2,2) cup-one identity, on the same singular chains.
Its homotopy cochain on an ordered tetrahedron is
`φ(023) ψ(012) - φ(013) ψ(123)`.
The coboundary is `ψ ∪ φ - φ ∪ ψ` for closed degree-two cochains.
-/

public section

noncomputable section
open CategoryTheory AlgebraicTopology
open scoped Simplicial
namespace IndexTheory.Donaldson
open DifferentialGeometry.Topology
universe u
variable {X : Type u} [TopologicalSpace X]

private def cochainValue {n : ℕ} (φ : integralSingularCochain n X)
    (σ : integralSingularSimplex n X) : ℤ := (φ (integralSimplexChain n σ)).down

/-- The explicit degree-(2,2) cup-one cochain, with its sign convention fixed. -/
def cupOneTwo (φ ψ : integralSingularCochain 2 X) : integralSingularCochain 3 X :=
  (integralSingularChainBasis 3 X).constr ℕ (fun σ => ULift.up
    (cochainValue φ ((TopCat.toSSet.obj (TopCat.of X)).δ 1 σ) *
      cochainValue ψ ((TopCat.toSSet.obj (TopCat.of X)).δ 3 σ) -
    cochainValue φ ((TopCat.toSSet.obj (TopCat.of X)).δ 2 σ) *
      cochainValue ψ ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ)))

private theorem cupOneTwo_simplex (φ ψ : integralSingularCochain 2 X)
    (σ : integralSingularSimplex 3 X) :
    (cupOneTwo φ ψ (integralSimplexChain 3 σ)).down =
      cochainValue φ ((TopCat.toSSet.obj (TopCat.of X)).δ 1 σ) *
        cochainValue ψ ((TopCat.toSSet.obj (TopCat.of X)).δ 3 σ) -
      cochainValue φ ((TopCat.toSSet.obj (TopCat.of X)).δ 2 σ) *
        cochainValue ψ ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ) := by
  rw [← integralSingularChainBasis_apply]
  exact congrArg ULift.down ((integralSingularChainBasis 3 X).constr_basis ℕ _ σ)

private theorem degreeTwo_cocycle_value (φ : integralSingularCochain 2 X)
    (hφ : integralSingularCoboundary X 2 3 φ = 0)
    (σ : integralSingularSimplex 3 X) :
    cochainValue φ ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ) -
    cochainValue φ ((TopCat.toSSet.obj (TopCat.of X)).δ 1 σ) +
    cochainValue φ ((TopCat.toSSet.obj (TopCat.of X)).δ 2 σ) -
    cochainValue φ ((TopCat.toSSet.obj (TopCat.of X)).δ 3 σ) = 0 := by
  have h := congrArg ULift.down (LinearMap.congr_fun hφ (integralSimplexChain 3 σ))
  change (φ ((integralSingularChains X).d 3 2 (integralSimplexChain 3 σ))).down = 0 at h
  rw [integralSimplexChain_boundary 2] at h
  simpa [cochainValue, Fin.sum_univ_succ, map_sum, map_zsmul, sub_eq_add_neg, add_assoc] using h

private theorem cupOneTwo_boundary_simplex (φ ψ : integralSingularCochain 2 X)
    (hφ : integralSingularCoboundary X 2 3 φ = 0)
    (hψ : integralSingularCoboundary X 2 3 ψ = 0)
    (σ : integralSingularSimplex 4 X) :
    (cupOneTwo φ ψ ((integralSingularChains X).d 4 3 (integralSimplexChain 4 σ))).down =
    cochainValue ψ ((TopCat.toSSet.obj (TopCat.of X)).δ 3
      ((TopCat.toSSet.obj (TopCat.of X)).δ 4 σ)) *
      cochainValue φ ((TopCat.toSSet.obj (TopCat.of X)).δ 0
        ((TopCat.toSSet.obj (TopCat.of X)).δ 1 σ)) -
    cochainValue φ ((TopCat.toSSet.obj (TopCat.of X)).δ 3
      ((TopCat.toSSet.obj (TopCat.of X)).δ 4 σ)) *
      cochainValue ψ ((TopCat.toSSet.obj (TopCat.of X)).δ 0
        ((TopCat.toSSet.obj (TopCat.of X)).δ 1 σ)) := by
  let S := TopCat.toSSet.obj (TopCat.of X)
  have a2 := degreeTwo_cocycle_value φ hφ (S.δ 2 σ)
  have a3 := degreeTwo_cocycle_value φ hφ (S.δ 3 σ)
  have a1 := degreeTwo_cocycle_value φ hφ (S.δ 1 σ)
  have b4 := degreeTwo_cocycle_value ψ hψ (S.δ 4 σ)
  have b0 := degreeTwo_cocycle_value ψ hψ (S.δ 0 σ)
  rw [integralSimplexChain_boundary 3]
  erw [map_sum]
  simp only [map_zsmul, ULift.add_down, ULift.smul_down,
    Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_zsmul, Fin.val_succ,
    cupOneTwo_simplex, Fin.sum_univ_zero, add_zero]
  norm_num only [Fin.val_zero, Fin.val_succ, pow_zero, pow_one, neg_one_sq, pow_succ,
    Int.reduceNeg, Int.reduceMul, Int.reduceAdd, Int.reducePow, one_smul, neg_one_smul,
    smul_eq_mul] at *
  simp only [show (0 : Fin 4).succ = (1 : Fin 5) by decide,
    show (0 : Fin 3).succ.succ = (2 : Fin 5) by decide,
    show (0 : Fin 2).succ.succ.succ = (3 : Fin 5) by decide,
    show (0 : Fin 1).succ.succ.succ.succ = (4 : Fin 5) by decide]
  have d00 : S.δ 0 (S.δ 0 σ) = S.δ 0 (S.δ 1 σ) := by
    simpa using (SSet.δ_comp_δ_apply (S := S) (i := (0 : Fin 4)) (j := 0) (by decide) σ).symm
  have d10 : S.δ 1 (S.δ 0 σ) = S.δ 0 (S.δ 2 σ) := by
    simpa using (SSet.δ_comp_δ_apply (S := S) (i := (0 : Fin 4)) (j := 1) (by decide) σ).symm
  have d11 : S.δ 1 (S.δ 1 σ) = S.δ 1 (S.δ 2 σ) := by
    simpa using (SSet.δ_comp_δ_apply (S := S) (i := (1 : Fin 4)) (j := 1) (by decide) σ).symm
  have d20 : S.δ 2 (S.δ 0 σ) = S.δ 0 (S.δ 3 σ) := by
    simpa using (SSet.δ_comp_δ_apply (S := S) (i := (0 : Fin 4)) (j := 2) (by decide) σ).symm
  have d21 : S.δ 2 (S.δ 1 σ) = S.δ 1 (S.δ 3 σ) := by
    simpa using (SSet.δ_comp_δ_apply (S := S) (i := (1 : Fin 4)) (j := 2) (by decide) σ).symm
  have d22 : S.δ 2 (S.δ 2 σ) = S.δ 2 (S.δ 3 σ) := by
    simpa using (SSet.δ_comp_δ_apply (S := S) (i := (2 : Fin 4)) (j := 2) (by decide) σ).symm
  have d30 : S.δ 3 (S.δ 0 σ) = S.δ 0 (S.δ 4 σ) := by
    simpa using (SSet.δ_comp_δ_apply (S := S) (i := (0 : Fin 4)) (j := 3) (by decide) σ).symm
  have d31 : S.δ 3 (S.δ 1 σ) = S.δ 1 (S.δ 4 σ) := by
    simpa using (SSet.δ_comp_δ_apply (S := S) (i := (1 : Fin 4)) (j := 3) (by decide) σ).symm
  have d32 : S.δ 3 (S.δ 2 σ) = S.δ 2 (S.δ 4 σ) := by
    simpa using (SSet.δ_comp_δ_apply (S := S) (i := (2 : Fin 4)) (j := 3) (by decide) σ).symm
  have d33 : S.δ 3 (S.δ 3 σ) = S.δ 3 (S.δ 4 σ) := by
    simpa using (SSet.δ_comp_δ_apply (S := S) (i := (3 : Fin 4)) (j := 3) (by decide) σ).symm
  dsimp only [S] at *
  simp only [d00, d10, d11, d20, d21, d22, d30, d31, d32, d33] at *
  linear_combination
    cochainValue ψ ((TopCat.toSSet.obj (TopCat.of X)).δ 0 ((TopCat.toSSet.obj (TopCat.of X)).δ 4 σ))
      * a2 -
    cochainValue ψ ((TopCat.toSSet.obj (TopCat.of X)).δ 0 ((TopCat.toSSet.obj (TopCat.of X)).δ 1 σ))
      * a3 -
    cochainValue ψ ((TopCat.toSSet.obj (TopCat.of X)).δ 3 ((TopCat.toSSet.obj (TopCat.of X)).δ 4 σ))
      * a1 +
    cochainValue φ ((TopCat.toSSet.obj (TopCat.of X)).δ 1 ((TopCat.toSSet.obj (TopCat.of X)).δ 2 σ))
      * b4 +
    cochainValue φ ((TopCat.toSSet.obj (TopCat.of X)).δ 2 ((TopCat.toSSet.obj (TopCat.of X)).δ 3 σ))
      * b0

private theorem capTwoTwo_simplex (φ ψ : integralSingularCochain 2 X)
    (σ : integralSingularSimplex 4 X) :
    (ψ (integralSingularCapProduct 2 2 φ (integralSimplexChain 4 σ))).down =
    cochainValue φ ((TopCat.toSSet.obj (TopCat.of X)).δ 3
      ((TopCat.toSSet.obj (TopCat.of X)).δ 4 σ)) *
      cochainValue ψ ((TopCat.toSSet.obj (TopCat.of X)).δ 0
        ((TopCat.toSSet.obj (TopCat.of X)).δ 1 σ)) := by
  let S := TopCat.toSSet.obj (TopCat.of X)
  have hf : (SimplexCategory.subinterval 0 2 (by decide : 0 + 2 ≤ 4)) =
      SimplexCategory.δ (3 : Fin 4) ≫ SimplexCategory.δ (4 : Fin 5) := by
    ext i
    fin_cases i <;> rfl
  have hb : (SimplexCategory.subinterval 2 2 (by decide : 2 + 2 ≤ 4)) =
      SimplexCategory.δ (0 : Fin 4) ≫ SimplexCategory.δ (1 : Fin 5) := by
    ext i
    fin_cases i <;> rfl
  have hf' : S.map (SimplexCategory.subinterval 0 2 (by decide : 0 + 2 ≤ 4)).op σ =
      S.δ 3 (S.δ 4 σ) := by
    rw [hf, op_comp]
    exact CategoryTheory.Functor.map_comp_apply S _ _ σ
  have hb' : S.map (SimplexCategory.subinterval 2 2 (by decide : 2 + 2 ≤ 4)).op σ =
      S.δ 0 (S.δ 1 σ) := by
    rw [hb, op_comp]
    exact CategoryTheory.Functor.map_comp_apply S _ _ σ
  erw [integralSingularCapProduct_simplex 2 2 φ σ, map_zsmul, ULift.smul_down]
  rw [hf', hb']
  rfl

/-- For actual closed degree-two cochains the failure of cup commutativity is
an explicit actual coboundary, with no topological or finiteness hypothesis. -/
theorem cupOneTwo_coboundary (φ ψ : integralSingularCochain 2 X)
    (hφ : integralSingularCoboundary X 2 3 φ = 0)
    (hψ : integralSingularCoboundary X 2 3 ψ = 0) :
    integralSingularCoboundary X 3 4 (cupOneTwo φ ψ) =
      φ.comp (integralSingularCapProduct 2 2 ψ) -
        ψ.comp (integralSingularCapProduct 2 2 φ) := by
  apply (integralSingularChainBasis 4 X).ext
  intro σ
  rw [integralSingularChainBasis_apply]
  apply ULift.ext
  change (cupOneTwo φ ψ ((integralSingularChains X).d 4 3
    (integralSimplexChain 4 σ))).down =
    (φ (integralSingularCapProduct 2 2 ψ (integralSimplexChain 4 σ)) -
      ψ (integralSingularCapProduct 2 2 φ (integralSimplexChain 4 σ))).down
  rw [ULift.sub_down, capTwoTwo_simplex, capTwoTwo_simplex]
  exact cupOneTwo_boundary_simplex φ ψ hφ hψ σ

private theorem degreeTwo_closed
    (φ : LinearMap.ker ((integralSingularCochains X).sc 2).g.hom) :
    integralSingularCoboundary X 2 3 φ.val = 0 := by
  have h := φ.property
  change integralSingularCoboundary X 2 ((ComplexShape.up ℕ).next 2) φ.val = 0 at h
  rwa [CochainComplex.next] at h

/-- The intersection form on actual representatives is the ordinary
Alexander–Whitney product: evaluate the first cochain on the front face
and the second cochain on the back face, and then sum over the cycle. -/
theorem intersectionForm_classes
    (φ ψ : LinearMap.ker ((integralSingularCochains X).sc 2).g.hom)
    (c : LinearMap.ker ((integralSingularChains X).sc 4).g.hom) :
    intersectionForm (moduleHomologyClass ((integralSingularChains X).sc 4) c)
      (moduleHomologyClass ((integralSingularCochains X).sc 2) φ)
      (moduleHomologyClass ((integralSingularCochains X).sc 2) ψ) =
    ((show integralSingularCochain 2 X from ψ.val)
      (integralSingularCapProduct 2 2 φ.val c.val)).down := by
  change capEvaluation 2 _ (integralSingularCohomologyCapProduct 2 2 _ _) = _
  erw [integralSingularCohomologyCapProduct_class 2 2 φ c]
  have h := capEvaluation_class 2 ψ
    (integralSingularCapCycleMap 2 2 φ.val (degreeTwo_closed φ) c)
  erw [integralSingularCapCycleMap_apply] at h
  exact h

/-- The actual integral pairing is symmetric for EVERY degree-four homology
class. Compactness, manifold structure, and simple connectivity are unnecessary. -/
theorem intersectionForm_isSymm (u : integralSingularHomology 4 X) :
    LinearMap.BilinForm.IsSymm (intersectionForm u) := by
  constructor
  intro a b
  obtain ⟨φ, rfl⟩ := moduleHomologyClass_surjective ((integralSingularCochains X).sc 2) a
  obtain ⟨ψ, rfl⟩ := moduleHomologyClass_surjective ((integralSingularCochains X).sc 2) b
  obtain ⟨c, rfl⟩ := moduleHomologyClass_surjective ((integralSingularChains X).sc 4) u
  erw [intersectionForm_classes φ ψ c, intersectionForm_classes ψ φ c]
  have h := LinearMap.congr_fun
    (cupOneTwo_coboundary φ.val ψ.val (degreeTwo_closed φ) (degreeTwo_closed ψ)) c.val
  have hc : (integralSingularChains X).d 4 3 c.val = 0 := by
    have h := c.property
    change (integralSingularChains X).d 4 ((ComplexShape.down ℕ).next 4) c.val = 0 at h
    rwa [ChainComplex.next_nat_succ] at h
  change cupOneTwo φ.val ψ.val ((integralSingularChains X).d 4 3 c.val) =
    (show integralSingularCochain 2 X from φ.val) (integralSingularCapProduct 2 2 ψ.val c.val) -
    (show integralSingularCochain 2 X from ψ.val) (integralSingularCapProduct 2 2 φ.val c.val) at h
  rw [hc, map_zero] at h
  exact congrArg ULift.down ((sub_eq_zero.mp h.symm).symm)

end IndexTheory.Donaldson
