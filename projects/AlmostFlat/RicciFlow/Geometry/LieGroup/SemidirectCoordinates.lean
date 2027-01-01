/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.OrderedCoordinates
import RicciFlow.Geometry.LieGroup.SemidirectProduct
import RicciFlow.Geometry.LieGroup.OneParameterHom

/-! # Constructing ordered exponential coordinates on semidirect products

The actual coordinate diffeomorphism is the product of the two factor
coordinate diffeomorphisms, followed by the canonical semidirect-product
coordinate diffeomorphism. Its ordered exponentials first use the normal
factor and then the acting factor. Naturality of the actual one-parameter
curves identifies this product with the claimed exponential coordinates.
-/

noncomputable section
open Function Manifold
open scoped Manifold ContDiff
namespace SemidirectProduct
variable {N G : Type*} [Group N] [Group G] (ρ : G →* MulAut N)
  [TopologicalSpace N] [TopologicalSpace G]
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  [ChartedSpace H N] [ChartedSpace H' G]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F H')
  [LieGroup I ∞ N] [LieGroup J ∞ G]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [CompleteSpace E] [CompleteSpace F]
  [T2Space N] [T2Space G] [I.Boundaryless] [J.Boundaryless]
  [LieGroup (I.prod J) ∞ (N ⋊[ρ] G)]
  {ι κ : Type*} [Fintype ι] [Fintype κ]
open LieGroup

private def splitCoordinates :
    ((ι ⊕ κ) → ℝ) ≃ₘ^∞⟮𝓘(ℝ, (ι ⊕ κ) → ℝ),
      𝓘(ℝ, ι → ℝ).prod 𝓘(ℝ, κ → ℝ)⟯ ((ι → ℝ) × (κ → ℝ)) where
  toEquiv := Equiv.sumArrowEquivProdArrow ι κ ℝ
  contMDiff_toFun := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (LinearEquiv.sumArrowLequivProdArrow ι κ ℝ ℝ).toContinuousLinearEquiv.contDiff.contMDiff
  contMDiff_invFun := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact
      (LinearEquiv.sumArrowLequivProdArrow ι κ ℝ ℝ).toContinuousLinearEquiv.symm.contDiff.contMDiff

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [Fintype ι] in
private theorem map_orderedExponential_inl
    (v : ι → GroupLieAlgebra I N) (l : List ι) (t : ι → ℝ) :
    (inl : N →* N ⋊[ρ] G) (orderedExponential v l t) =
      orderedExponential
        (fun i => homTangentMap (I := I) (I' := I.prod J) (inl : N →* N ⋊[ρ] G) (v i)) l t := by
  induction l with
  | nil => simp only [orderedExponential_nil, map_one]
  | cons i l ih =>
    rw [orderedExponential_cons, map_mul, map_oneParameterCurve _ (contMDiff_inl ρ I J),
      ih, orderedExponential_cons]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [Fintype κ] in
private theorem map_orderedExponential_inr
    (v : κ → GroupLieAlgebra J G) (l : List κ) (t : κ → ℝ) :
    (inr : G →* N ⋊[ρ] G) (orderedExponential v l t) =
      orderedExponential
        (fun i => homTangentMap (I := J) (I' := I.prod J) (inr : G →* N ⋊[ρ] G) (v i)) l t := by
  induction l with
  | nil => simp only [orderedExponential_nil, map_one]
  | cons i l ih =>
    rw [orderedExponential_cons, map_mul, map_oneParameterCurve _ (contMDiff_inr ρ I J),
      ih, orderedExponential_cons]

private def factorCoordinates
    (cN : OrderedExponentialCoordinates (I := I) (G := N) ι)
    (cG : OrderedExponentialCoordinates (I := J) (G := G) κ) :
    ((ι → ℝ) × (κ → ℝ)) ≃ₘ^∞⟮𝓘(ℝ, ι → ℝ).prod 𝓘(ℝ, κ → ℝ), I.prod J⟯ (N × G) where
  toEquiv := cN.diffeomorph.toEquiv.prodCongr cG.diffeomorph.toEquiv
  contMDiff_toFun := (cN.diffeomorph.contMDiff.comp contMDiff_fst).prodMk
    (cG.diffeomorph.contMDiff.comp contMDiff_snd)
  contMDiff_invFun := (cN.diffeomorph.symm.contMDiff.comp contMDiff_fst).prodMk
    (cG.diffeomorph.symm.contMDiff.comp contMDiff_snd)

set_option backward.isDefEq.respectTransparency false in
/-- Genuine global second-kind coordinates on the actual semidirect Lie group.
The semidirect Lie-group instance can be supplied by `lieGroup_of_contMDiff`. -/
def orderedCoordinates
    (cN : OrderedExponentialCoordinates (I := I) (G := N) ι)
    (cG : OrderedExponentialCoordinates (I := J) (G := G) κ) :
    OrderedExponentialCoordinates (I := I.prod J) (G := N ⋊[ρ] G) (ι ⊕ κ) where
  vectors := Sum.elim
    (fun i => homTangentMap (I := I) (I' := I.prod J) (inl : N →* N ⋊[ρ] G) (cN.vectors i))
    (fun j => homTangentMap (I := J) (I' := I.prod J) (inr : G →* N ⋊[ρ] G) (cG.vectors j))
  order := cN.order.map Sum.inl ++ cG.order.map Sum.inr
  diffeomorph := ((splitCoordinates (ι := ι) (κ := κ)).trans
    (factorCoordinates I J cN cG)).trans (diffeomorphProd ρ I J (n := ∞)).symm
  apply_eq t := by
    change (⟨cN.diffeomorph (fun i => t (Sum.inl i)),
      cG.diffeomorph (fun j => t (Sum.inr j))⟩ : N ⋊[ρ] G) = _
    rw [mk_eq_inl_mul_inr, cN.apply_eq, cG.apply_eq,
      map_orderedExponential_inl ρ I J, map_orderedExponential_inr ρ I J]
    simp only [orderedExponential, List.map_append, List.prod_append, List.map_map,
      Function.comp_def, Sum.elim_inl, Sum.elim_inr]

end SemidirectProduct
