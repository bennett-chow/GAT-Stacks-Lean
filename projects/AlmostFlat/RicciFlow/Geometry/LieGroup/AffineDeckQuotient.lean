/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.CoframeAffineAction
import RicciFlow.Geometry.LieGroup.CoframeDeckTower
import RicciFlow.Geometry.LieGroup.AffineImageQuotient
import RicciFlow.Geometry.LieGroup.AffineCover
import RicciFlow.Algebra.Group.AffineImage
import RicciFlow.Topology.Manifold.OrbitIdentification

/-! # An actual affine presentation from a finite regular coframe cover

The full deck group of the simply connected covering tower acts affinely by
the derived coframe transformation law. Its actual affine image is free and
proper, its translation index is bounded by the given finite deck group,
and its smooth quotient is the original compact base on every representative.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Function Manifold DifferentialGeometry SemidirectProduct MulAction
open scoped Manifold ContDiff
namespace LieGroup
variable {E P Q L : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup L] [NormedSpace ℝ L]
  {H K T : Type*} [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace T]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {J : ModelWithCorners ℝ P K} {J' : ModelWithCorners ℝ Q T}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [T2Space G] [SimplyConnectedSpace G] [LocallyPathConnectedSpace G]
  {X B : Type*} [TopologicalSpace X] [ChartedSpace K X]
  [TopologicalSpace B] [ChartedSpace T B] [T2Space B] [CompactSpace B]
  {Γ : Type*} [Group Γ] [Finite Γ] [MulAction Γ X] [ContMDiffConstSMul J ∞ Γ X]

/-- A smooth coframe-compatible simply connected cover and a finite regular
coframe action produce the actual smooth affine quotient of the original
base, with discrete cocompact translations and controlled translation index. -/
theorem exists_affineDeckQuotient
    (p : G → X) (hp : IsLocalDiffeomorph I J ∞ p)
    (hpcover : IsCoveringMap p) (hpsurj : Surjective p)
    (π : X → B) (hπ : IsQuotientCoveringMap π Γ)
    (hπsmooth : IsLocalDiffeomorph J J' ∞ π)
    (omega : ∀ x : X, TangentSpace J x →L[ℝ] L) (A : E ≃L[ℝ] L)
    (hcoframe : ∀ g v, omega (p g) (mfderiv I J p g v) = A (maurerCartan (I := I) g v))
    (ρ : Γ → L →L[ℝ] L)
    (htransform : ∀ a x v, omega (a • x) (mfderiv J J (fun y : X => a • y) x v) =
      ρ a (omega x v)) :
    let _ : LocallyCompactSpace G := by
      let : LocallyCompactSpace H := I.locallyCompactSpace
      exact ChartedSpace.locallyCompactSpace H G
    ∃ σ : coveringDeckGroup (π ∘ p) →* G ⋊[MonoidHom.id (MulAut G)] MulAut G,
      Injective σ ∧ (∀ (d : coveringDeckGroup (π ∘ p)) (x : G), σ d • x = d • x) ∧
      (translationKernel σ.range).index ≤ Nat.card Γ ∧
      ∃ (hproper : ProperlyDiscontinuousSMul σ.range G)
        (hfree : IsCancelSMul σ.range G) (hsmooth : ContMDiffConstSMul I ∞ σ.range G),
        let _ := hproper
        let _ := hfree
        let _ := hsmooth
        let _ : ContinuousConstSMul σ.range G :=
          ContMDiffConstSMul.continuousConstSMul (I := I) ∞
        DiscreteTopology (translationSubgroup σ.range) ∧
        CompactSpace (orbitRel.Quotient (translationSubgroup σ.range) G) ∧
        ∃ e : orbitRel.Quotient σ.range G ≃ₘ⟮I, J'⟯ B,
          ∀ x : G, e (Quotient.mk (orbitRel σ.range G) x) = π (p x) := by
  let : LocallyCompactSpace G := by
    let : LocallyCompactSpace H := I.locallyCompactSpace
    exact ChartedSpace.locallyCompactSpace H G
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let Δ := coveringDeckGroup (π ∘ p)
  have hq : IsLocalDiffeomorph I J' ∞ (π ∘ p) :=
    fun x => (hp x).comp J' (P := B) (hπsmooth (p x))
  let : ContMDiffConstSMul I ∞ Δ G := ⟨coveringDeckGroup_contMDiff hq⟩
  have hqcover := hπ.comp_isQuotientCoveringMap hpcover hpsurj
  let : IsCancelSMul Δ G := hqcover.isCancelSMul
  let : ProperlyDiscontinuousSMul Δ G :=
    coveringDeckGroup_properlyDiscontinuousSMul hqcover.isCoveringMap hqcover.surjective
  let proj := hπ.deckProjection hp.contMDiff.continuous (1 : G)
  let F : Γ → E →L[ℝ] E := fun a =>
    A.symm.toContinuousLinearMap.comp ((ρ a).comp A.toContinuousLinearMap)
  let C : Δ → E →L[ℝ] E := F ∘ proj
  have hC : ∀ d g v, maurerCartan (I := I) (d • g)
      (mfderiv I I (fun x : G => d • x) g v) = C d (maurerCartan g v) :=
    maurerCartan_deckTower p hp π hπ hπsmooth omega A hcoframe ρ htransform
  let σ := coframeAffineRepresentation C hC
  have heq : ∀ d x, σ d • x = d • x := coframeAffineRepresentation_smul C hC
  have hrange : Set.range C = Set.range F :=
    (hπ.deckProjection_surjective hpcover hpsurj (1 : G)).range_comp F
  have hfiniteC : Finite (Set.range C) := by rw [hrange]; infer_instance
  let := hfiniteC
  have hlin : (rightHom.comp σ) = coframeActionRepresentation C hC := rfl
  have hindex : (translationKernel σ.range).index ≤ Nat.card Γ := by
    rw [translationKernel_range_index, hlin, card_range_coframeActionRepresentation, hrange]
    exact Nat.card_le_card_of_surjective (Set.rangeFactorization F)
      Set.rangeFactorization_surjective
  let e₁ : G ≃ₘ^1⟮I, I⟯ G := Diffeomorph.refl I G 1
  have hproper : ProperlyDiscontinuousSMul σ.range G :=
    properlyDiscontinuousSMul_affineImage σ e₁ (fun d x => (heq d x).symm)
  have hfree : IsCancelSMul σ.range G :=
    isCancelSMul_affineImage σ e₁ (fun d x => (heq d x).symm)
  have hsmooth : ContMDiffConstSMul I ∞ σ.range G :=
    contMDiffConstSMul_affineImage σ (contMDiff_coframeActionAut C hC)
  let := hproper
  let := hfree
  let := hsmooth
  let : ContinuousConstSMul σ.range G := ContMDiffConstSMul.continuousConstSMul (I := I) ∞
  have hfiber : ∀ x y : G, (π ∘ p) x = (π ∘ p) y ↔ x ∈ orbit σ.range y := by
    intro x y
    rw [hqcover.apply_eq_iff_mem_orbit]
    constructor
    · rintro ⟨d, rfl⟩
      exact ⟨σ.rangeRestrict d, heq d y⟩
    · rintro ⟨a, ha⟩
      obtain ⟨d, hd⟩ := a.property
      refine ⟨d, ?_⟩
      change d • y = x
      rw [← heq d y, hd]
      exact ha
  obtain ⟨e, he⟩ := exists_orbitQuotient_diffeomorph hq hqcover.surjective hfiber
  let : CompactSpace (orbitRel.Quotient σ.range G) := e.toHomeomorph.symm.compactSpace
  let : Finite (rightHom.comp σ).range := by
    rw [hlin]
    exact finite_range_coframeActionRepresentation C hC
  let : (translationKernel σ.range).FiniteIndex := translationKernel_range_finiteIndex σ
  exact ⟨σ, coframeAffineRepresentation_injective C hC, heq, hindex, hproper, hfree,
    hsmooth, discreteTopology_translationSubgroup σ.range,
    compactSpace_translationQuotient σ.range, e, he⟩

end LieGroup
