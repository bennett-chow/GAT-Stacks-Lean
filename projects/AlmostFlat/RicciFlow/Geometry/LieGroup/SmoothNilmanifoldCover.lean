/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.WeakAffineQuotient
import RicciFlow.Geometry.LieGroup.SmoothTranslationCover
import RicciFlow.Geometry.Manifold.CompactDiffeomorphSmoothing

/-! # A smooth nilmanifold cover from a complete equivariant weak coframe

The normalized C1 development and its actual affine representation remain
unchanged. Compact smoothing constructs a smooth identification of the base
with the same affine quotient, and hence a smooth finite regular nilmanifold
cover of the same degree. The smoothed identification is a new map: its
representative formula is not identified with the original weak development.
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

private local instance (s : OrderedIntegration L) : IsTopologicalGroup s.Group :=
  topologicalGroup_of_lieGroup s.model ∞
private local instance (s : OrderedIntegration L) (Λ : Subgroup s.Group) :
    ContMDiffConstSMul s.model ∞ Λ s.Group :=
  ⟨fun a => contMDiff_mul_left (I := s.model) (n := ∞) (a := (a : s.Group))⟩
private local instance (s : OrderedIntegration L)
    (Δ : Subgroup (s.Group ⋊[MonoidHom.id (MulAut s.Group)] MulAut s.Group))
    [ContinuousConstSMul Δ s.Group] : ContinuousConstSMul (translationKernel Δ) s.Group :=
  ⟨fun a => continuous_const_smul (a : Δ)⟩
private local instance (s : OrderedIntegration L)
    (Δ : Subgroup (s.Group ⋊[MonoidHom.id (MulAut s.Group)] MulAut s.Group))
    [ContMDiffConstSMul s.model ∞ Δ s.Group] :
    ContMDiffConstSMul s.model ∞ (translationKernel Δ) s.Group :=
  ⟨fun a => contMDiff_const_smul (I := s.model) (n := ∞) (a : Δ)⟩

/-- A complete equivariant weak nilpotent coframe constructs a smooth affine
quotient presentation and its smooth finite regular nilmanifold cover. The
original normalized C1 development retains its exact differential and affine
equivariance; the smooth quotient identification is allowed to be different. -/
theorem exists_smooth_nilmanifoldCover_of_complete_weak_coframe (s : OrderedIntegration L)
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
    Module.finrank ℝ s.Model = Module.finrank ℝ P ∧
    ∃ (e : N ≃ₘ^1⟮J, s.model⟯ s.Group)
      (σ : Γ →* s.Group ⋊[MonoidHom.id (MulAut s.Group)] MulAut s.Group),
      e p = 1 ∧
      (∀ x, s.tangentEquiv.toLinearEquiv.toContinuousLinearEquiv.symm.toContinuousLinearMap.comp
        (leftTrivializedDifferential (I := s.model) (J := J) e x) = omega x) ∧
      (∀ a, (σ a).right = s.integrateRepresentation ρ hρ a) ∧
      (∀ a x, e (a • x) = σ a • e x) ∧ Function.Injective σ ∧
      (translationKernel σ.range).index = Nat.card (Set.range ρ) ∧
      ∃ (hproper : ProperlyDiscontinuousSMul σ.range s.Group)
        (hfree : IsCancelSMul σ.range s.Group)
        (hsmooth : ContMDiffConstSMul s.model ∞ σ.range s.Group),
        let : ProperlyDiscontinuousSMul σ.range s.Group := hproper
        let : IsCancelSMul σ.range s.Group := hfree
        let : ContMDiffConstSMul s.model ∞ σ.range s.Group := hsmooth
        let : ContinuousConstSMul σ.range s.Group :=
          ContMDiffConstSMul.continuousConstSMul (I := s.model) ∞
        DiscreteTopology (translationSubgroup σ.range) ∧
        CompactSpace (orbitRel.Quotient (translationSubgroup σ.range) s.Group) ∧
        IsManifold s.model ∞ (orbitRel.Quotient (translationSubgroup σ.range) s.Group) ∧
        Finite (σ.range ⧸ translationKernel σ.range) ∧
        let : MulAction (σ.range ⧸ translationKernel σ.range)
            (orbitRel.Quotient (translationSubgroup σ.range) s.Group) :=
          (translationQuotientDiffeomorph s.model σ.range).symm.toEquiv.mulAction
            (σ.range ⧸ translationKernel σ.range)
        ∃ (q : orbitRel.Quotient Γ N ≃ₘ⟮J, s.model⟯ orbitRel.Quotient σ.range s.Group)
          (π : orbitRel.Quotient (translationSubgroup σ.range) s.Group → orbitRel.Quotient Γ N),
          IsLocalDiffeomorph s.model J ∞ π ∧
          IsQuotientCoveringMap π (σ.range ⧸ translationKernel σ.range) ∧
          (∀ y, Finite (π ⁻¹' {y}) ∧ Nat.card (π ⁻¹' {y}) = Nat.card (Set.range ρ)) ∧
          ∀ x, π (Quotient.mk (orbitRel (translationSubgroup σ.range) s.Group) x) =
            q.symm (Quotient.mk (orbitRel σ.range s.Group) x) := by
  let : ContinuousConstSMul Γ N := ContMDiffConstSMul.continuousConstSMul (I := J) ∞
  let : LocallyCompactSpace N := by
    let : LocallyCompactSpace K := J.locallyCompactSpace
    exact ChartedSpace.locallyCompactSpace K N
  obtain ⟨hnil, hsimp, e, σ, hep, he, hright, heq, hinj, hindex, hdisc, hcompact,
      hproper, hfree, hsmooth, hquot⟩ :=
    s.exists_nilpotent_affineQuotient_of_complete_weak_coframe
      g hg omega homega hweak hcoframe hC hlower ρ hρ htransform p
  let : ProperlyDiscontinuousSMul σ.range s.Group := hproper
  let : IsCancelSMul σ.range s.Group := hfree
  let : ContMDiffConstSMul s.model ∞ σ.range s.Group := hsmooth
  let : ContinuousConstSMul σ.range s.Group :=
    ContMDiffConstSMul.continuousConstSMul (I := s.model) ∞
  obtain ⟨q1, _⟩ := hquot
  obtain ⟨q⟩ := q1.nonempty_smooth
  let : (translationKernel σ.range).FiniteIndex := by
    constructor
    rw [hindex]
    exact Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩
  have hdim : Module.finrank ℝ P = Module.finrank ℝ L :=
    (LinearEquiv.ofBijective (omega p).toLinearMap (hcoframe p)).finrank_eq
  refine ⟨hnil, hsimp, s.finrank_model.trans hdim.symm, e, σ, hep, he, hright,
    heq, hinj, hindex, hproper, hfree, hsmooth, hdisc, hcompact,
    inferInstance, inferInstance, ?_⟩
  let : MulAction (σ.range ⧸ translationKernel σ.range)
      (orbitRel.Quotient (translationSubgroup σ.range) s.Group) :=
    (translationQuotientDiffeomorph s.model σ.range).symm.toEquiv.mulAction
      (σ.range ⧸ translationKernel σ.range)
  obtain ⟨π, hlocal, hcover, hcard, hπ⟩ := exists_smooth_translationCover s.model σ.range q
  refine ⟨q, π, hlocal, hcover, ?_, hπ⟩
  intro y
  exact ⟨(hcard y).1, (hcard y).2.trans
    ((translationKernel_index σ.range).symm.trans hindex)⟩

end LieAlgebra.OrderedIntegration
