/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.WeakIntegratedComplete
import RicciFlow.Geometry.LieGroup.IntegratedAffineQuotient
import RicciFlow.Geometry.LieGroup.AffineImageLattice
import RicciFlow.Geometry.LieGroup.NilpotentIntegration

/-! # Complete equivariant weak coframes give actual nilpotent affine quotients

The development, genuine affine representation, and discrete cocompact
translation subgroup are constructed from the original weak coframe. The
linear image and translation index are exactly those of the specified original
Lie-algebra representation. The descended identification retains C¹ regularity.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Manifold MeasureTheory Set LieGroup DifferentialGeometry SemidirectProduct MulAction
open scoped Manifold ContDiff
namespace LieAlgebra.OrderedIntegration
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  [LieRing.IsNilpotent L] [cL : InnerProductSpace.Core ℝ L]
private local instance : NormedAddCommGroup L := cL.toNormedAddCommGroup
private local instance : InnerProductSpace ℝ L :=
  InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ L)
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [NeZero (Module.finrank ℝ P)]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ P K} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N]
  [T2Space N] [T2Space (TangentBundle J N)] [SigmaCompactSpace N]
  [SimplyConnectedSpace N] [LocallyPathConnectedSpace N]
  [MeasurableSpace P] [BorelSpace P] {μ : Measure P} [μ.IsAddHaarMeasure]
  {Γ : Type*} [_root_.Group Γ] [MulAction Γ N]
  [ProperlyDiscontinuousSMul Γ N] [IsCancelSMul Γ N]
  [ContMDiffConstSMul J ∞ Γ N] [CompactSpace (orbitRel.Quotient Γ N)]
private local instance : IsManifold J 1 N := IsManifold.of_le (n := ∞) (by decide)
private local instance (s : OrderedIntegration L) : LocallyCompactSpace s.Group :=
  s.coordinates.diffeomorph.toHomeomorph.locallyCompactSpace_iff.mp inferInstance
private local instance (s : OrderedIntegration L) :
    LieGroup s.model (minSmoothness ℝ 3) s.Group :=
  LieGroup.of_le (n := ∞) (by simp)

/-- A complete uniformly nondegenerate equivariant weak nilpotent coframe
constructs a faithful actual affine presentation. The translation subgroup is
discrete and cocompact, the translation index is the original holonomy order,
and the same normalized C¹ development induces the quotient diffeomorphism. -/
theorem exists_nilpotent_affineQuotient_of_complete_weak_coframe (s : OrderedIntegration L)
    (g : SmoothRiemannianMetric J N) (hg : RiemannianMetricComplete g)
    (omega : ∀ x : N, TangentSpace J x →L[ℝ] L)
    (homega : ∀ p, ContinuousOn (oneFormInExtChart omega p) (extChartAt J p).target)
    (hweak : ∀ p, HasWeakMaurerCartanEquationOn
      (oneFormInExtChart omega p) (extChartAt J p).target μ)
    (hcoframe : ∀ x, Function.Bijective (omega x))
    {C : ℝ} (hC : 0 ≤ C)
    (hlower : ∀ x : N, ∀ v : TangentSpace J x,
      Real.sqrt (g.inner x v v) ≤ C * ‖omega x v‖)
    (ρ : Representation ℝ Γ L) (hρ : ∀ a v w, ρ a ⁅v, w⁆ = ⁅ρ a v, ρ a w⁆)
    [Finite (Set.range ρ)]
    (htransform : ∀ (a : Γ) (x : N) (v : TangentSpace J x),
      omega (a • x) (mfderiv J J (fun y : N => a • y) x v) = ρ a (omega x v)) (p : N) :
    let : ContinuousConstSMul Γ N := ContMDiffConstSMul.continuousConstSMul (I := J) ∞
    let : LocallyCompactSpace N := by
      let : LocallyCompactSpace K := J.locallyCompactSpace
      exact ChartedSpace.locallyCompactSpace K N
    Group.IsNilpotent s.Group ∧ SimplyConnectedSpace s.Group ∧
    ∃ (e : N ≃ₘ^1⟮J, s.model⟯ s.Group)
      (σ : Γ →* s.Group ⋊[MonoidHom.id (MulAut s.Group)] MulAut s.Group),
      e p = 1 ∧
      (∀ x, s.tangentEquiv.toLinearEquiv.toContinuousLinearEquiv.symm.toContinuousLinearMap.comp
        (leftTrivializedDifferential (I := s.model) (J := J) e x) = omega x) ∧
      (∀ a, (σ a).right = s.integrateRepresentation ρ hρ a) ∧
      (∀ a x, e (a • x) = σ a • e x) ∧ Function.Injective σ ∧
      (translationKernel σ.range).index = Nat.card (Set.range ρ) ∧
      DiscreteTopology (translationSubgroup σ.range) ∧
      CompactSpace (orbitRel.Quotient (translationSubgroup σ.range) s.Group) ∧
      ∃ (hproper : ProperlyDiscontinuousSMul σ.range s.Group)
        (hfree : IsCancelSMul σ.range s.Group)
        (hsmooth : ContMDiffConstSMul s.model ∞ σ.range s.Group),
        let : ProperlyDiscontinuousSMul σ.range s.Group := hproper
        let : IsCancelSMul σ.range s.Group := hfree
        let : ContMDiffConstSMul s.model ∞ σ.range s.Group := hsmooth
        let : ContinuousConstSMul σ.range s.Group :=
          ContMDiffConstSMul.continuousConstSMul (I := s.model) ∞
        ∃ q : orbitRel.Quotient Γ N ≃ₘ^1⟮J, s.model⟯ orbitRel.Quotient σ.range s.Group,
          ∀ x, q (Quotient.mk (orbitRel Γ N) x) =
            Quotient.mk (orbitRel σ.range s.Group) (e x) := by
  let : ContinuousConstSMul Γ N := ContMDiffConstSMul.continuousConstSMul (I := J) ∞
  let : LocallyCompactSpace N := by
    let : LocallyCompactSpace K := J.locallyCompactSpace
    exact ChartedSpace.locallyCompactSpace K N
  obtain ⟨e, ⟨hep, he⟩, _⟩ :=
    s.existsUnique_C1_diffeomorph_of_complete_weak_coframe
      g hg omega homega hweak hcoframe hC hlower p
  let hact : ∀ a : Γ, MDifferentiable J J (fun x : N => a • x) :=
    fun a => (contMDiff_const_smul (I := J) (n := ∞) a).mdifferentiable (by simp)
  let σ := s.developmentAffineRepresentation ρ hρ e
    (e.contMDiff.mdifferentiable (by simp)) omega he hact htransform p
  have heq (a : Γ) (x : N) : e (a • x) = σ a • e x :=
    (s.developmentAffineRepresentation_smul ρ hρ e
      (e.contMDiff.mdifferentiable (by simp)) omega he hact htransform p a x).symm
  have hσ (a : Γ) : ContMDiff s.model s.model ∞ (σ a).right :=
    s.contMDiff_integrateRepresentation ρ hρ a
  let : Finite (rightHom.comp σ).range := by
    change Finite (s.integrateRepresentation ρ hρ).range
    exact s.finite_range_integrateRepresentation ρ hρ
  refine ⟨s.isNilpotent_group, inferInstance, e, σ, hep, he, fun _ => rfl, heq,
    ?_, ?_, discreteTopology_translationSubgroup_affineImage σ e heq,
    compactSpace_translationSubgroup_affineImage σ e heq hσ, ?_⟩
  · intro a b hab
    apply IsCancelSMul.right_cancel a b p
    apply e.injective
    change e (a • p) = e (b • p)
    rw [heq, heq, hab]
  · exact s.developmentAffineRepresentation_translation_index ρ hρ e
      (e.contMDiff.mdifferentiable (by simp)) omega he hact htransform p
  · refine ⟨properlyDiscontinuousSMul_affineImage σ e heq,
      isCancelSMul_affineImage σ e heq, contMDiffConstSMul_affineImage σ hσ, ?_⟩
    exact ⟨affineImageQuotientDiffeomorph σ e heq hσ,
      affineImageQuotientDiffeomorph_mk σ e heq hσ⟩

end LieAlgebra.OrderedIntegration
