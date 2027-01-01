/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.WeakCoframeCover
import RicciFlow.Geometry.Manifold.RealizationAction
import RicciFlow.Topology.Manifold.RealizationQuotient
import RicciFlow.Geometry.LieGroup.AffineDeckQuotient
import RicciFlow.Geometry.LieGroup.InfranilPresentation
import RicciFlow.Geometry.LieGroup.CompactTranslationQuotient

/-! # A nilpotent affine presentation of the original finite-cover target

The actual normalized weak coframe constructs its smooth realization and
nilpotent cover. The same finite deck action becomes smooth in that atlas.
Its canonical smooth quotient is identified with the original target through
the actual C1 projection and compact smoothing. The full covering deck group
then gives the affine presentation, with controlled translation index.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Manifold DifferentialGeometry LieGroup MulAction SemidirectProduct
open DifferentialGeometry.Topology.Manifold
open scoped Topology ContDiff Manifold ENNReal
namespace ContinuousLinearMap
private local instance {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (s : LieAlgebra.OrderedIntegration L) : LocallyCompactSpace s.Group :=
  s.coordinates.diffeomorph.toHomeomorph.locallyCompactSpace_iff.mp inferInstance
private local instance {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (s : LieAlgebra.OrderedIntegration L) : LocallyPathConnectedSpace s.Group :=
  s.coordinates.diffeomorph.toHomeomorph.locallyPathConnectedSpace
private local instance {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (s : LieAlgebra.OrderedIntegration L) :
    LieGroup s.model (minSmoothness ℝ 3) s.Group :=
  LieGroup.of_le (n := ∞) (by simp)
variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
  [FiniteDimensional ℝ L]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [MeasurableSpace P] [BorelSpace P] {μ : Measure P} [μ.IsAddHaarMeasure]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ P H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [CompactSpace X] [T2Space X] [PreconnectedSpace X]
  {R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ R K} [J.Boundaryless]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace K Y] [IsManifold J ∞ Y]
  [CompactSpace Y] [T2Space Y]
  {Γ : Type*} [Group Γ] [Finite Γ] [MulAction Γ X] [ContMDiffConstSMul I ∞ Γ X]

/-- A small normalized equivariant weak Lie coframe on an actual finite
regular cover produces an infranil presentation of the original smooth target.
The translation index is bounded by the original finite covering group. -/
theorem exists_infranilPresentation_of_small_normalized_weak_coframe_cover
    (gOld : SmoothRiemannianMetric I X)
    (B : L →L[ℝ] L →L[ℝ] L)
    (hskew : ∀ u v, B u v = -B v u)
    (hjac : ∀ u v w, B (B u v) w + B (B v w) u + B (B w u) v = 0)
    (omega : ∀ x : X, TangentSpace I x ≃L[ℝ] L)
    (homega : ∀ p, ContinuousOn
      (oneFormInExtChart (fun x => (omega x).toContinuousLinearMap) p)
      (extChartAt I p).target)
    (hweak : ∀ p,
      let a := oneFormInExtChart (fun x => (omega x).toContinuousLinearMap) p
      ∀ u v, ∀ f : P → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
        tsupport f ⊆ (extChartAt I p).target →
        (∫ y, (fderiv ℝ f y u) • a y v - (fderiv ℝ f y v) • a y u ∂μ) =
          ∫ y, f y • B (a y u) (a y v) ∂μ)
    (hmetric : ∀ x v, ‖omega x v‖ ^ 2 ≤ Real.exp 1 * gOld.inner x v v)
    (hdiam : ∀ x y, riemannianEDistOf gOld x y ≤ ENNReal.ofReal 1)
    (hsmall : ‖B‖ ≤ min (1 / 4096)
      (InnerProductSpace.operatorExpRadius (Module.finrank ℝ L) / 64))
    (A : Γ → L ≃L[ℝ] L)
    (htransform : ∀ a : Γ, ∀ x, (omega (a • x)).toContinuousLinearMap.comp
      (mfderiv I I (fun y : X => a • y) x) =
        (A a).toContinuousLinearMap.comp (omega x).toContinuousLinearMap)
    (π : X → Y) (hπ : IsQuotientCoveringMap π Γ)
    (hπlocal : IsLocalDiffeomorph I J 1 π) (p₀ : X) :
    letI := B.lieRingOfSkewJacobi hskew hjac
    letI := B.lieAlgebraOfSkewJacobi hskew hjac
    ∃ s : LieAlgebra.OrderedIntegration L,
      ∃ hnil : Group.IsNilpotent s.Group,
        let _ := hnil
        ∃ S : InfranilPresentation s.model s.Group J Y,
          (translationKernel S.affineGroup).index ≤ Nat.card Γ := by
  let _ : CompleteSpace L := FiniteDimensional.complete ℝ L
  let _ : ContinuousConstSMul Γ X := ContMDiffConstSMul.continuousConstSMul (I := I) ∞
  let _ : IsCancelSMul Γ X := hπ.isCancelSMul
  obtain ⟨f, hf, hreal⟩ := exists_nilpotent_cover_of_small_normalized_weak_coframe
    gOld B hskew hjac omega homega hweak hmetric hdiam hsmall p₀
  let cover (x : X) : ∃ p, x ∈ (f p).source := ⟨x, hf x⟩
  have hsmooth := smooth_action_of_coframe_realization (κ := X) f cover
    (fun x => (omega x).toContinuousLinearMap) A htransform
  have hbase := nonempty_smooth_orbitQuotient_of_realization (Γ := Γ) f cover π hπlocal
    hπ.surjective (fun _ _ => hπ.apply_eq_iff_mem_orbit)
  let _ := chartedSpaceOfOpenCover (fun p => (f p).toOpenPartialHomeomorph) cover
  obtain ⟨hsm, hrest⟩ := hreal
  let _ := hsm
  obtain ⟨omegaNew, hcoframe, _, _, _, hrel, _, hcharts, hcovering⟩ := hrest
  obtain ⟨c, theta, hsource, htheta, _, hinverse, hchart, _⟩ := hcharts
  obtain ⟨hact, hactform⟩ := hsmooth (fun x => (omegaNew x).toContinuousLinearMap)
    hrel c (fun x => ⟨x, hsource x⟩) theta htheta hinverse hchart
  let _ := hact
  obtain ⟨eY⟩ := hbase hsm hact
  let _ := B.lieRingOfSkewJacobi hskew hjac
  let _ := B.lieAlgebraOfSkewJacobi hskew hjac
  obtain ⟨s, hnil, _, p, _, hplocal, _, hpform, Λ, hpcover, _, _, _, _, _⟩ := hcovering
  let _ := hnil
  let πnew : X → orbitRel.Quotient Γ X := Quotient.mk (orbitRel Γ X)
  have hπnew : IsQuotientCoveringMap πnew Γ :=
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
  have hπnewlocal : IsLocalDiffeomorph 𝓘(ℝ, L) 𝓘(ℝ, L) ∞ πnew :=
    isLocalDiffeomorph_quotientMk_of_properlyDiscontinuousSMul (n := ∞) 𝓘(ℝ, L)
  let C : s.Model ≃L[ℝ] L := s.tangentEquiv.toLinearEquiv.toContinuousLinearEquiv.symm
  have hC (x : s.Group) (v : TangentSpace s.model x) :
      omegaNew (p x) (mfderiv s.model 𝓘(ℝ, L) p x v) = C (maurerCartan x v) := hpform x v
  have hAF (a : Γ) (x : X) (v : TangentSpace 𝓘(ℝ, L) x) :
      omegaNew (a • x) (mfderiv 𝓘(ℝ, L) 𝓘(ℝ, L) (fun y : X => a • y) x v) =
        (A a) (omegaNew x v) := congrArg (fun T : L →L[ℝ] L => T v) (hactform a x)
  obtain ⟨σ, _, _, hindex, hproper, hfree, hs, hdisc, hcompact, e, _⟩ :=
    exists_affineDeckQuotient p hplocal hpcover.isCoveringMap hpcover.surjective
      πnew hπnew hπnewlocal (fun x => (omegaNew x).toContinuousLinearMap) C hC
      (fun a => (A a).toContinuousLinearMap) hAF
  let _ := hproper
  let _ := hfree
  let _ := hs
  let _ : ContinuousConstSMul σ.range s.Group :=
    ContMDiffConstSMul.continuousConstSMul (I := s.model) ∞
  let _ := hcompact
  let _ : (translationKernel σ.range).FiniteIndex :=
    finiteIndex_translationKernel_of_compact s.model σ.range
  let _ : Finite (rightHom.comp σ.range.subtype).range :=
    Finite.of_equiv (σ.range ⧸ translationKernel σ.range)
      (QuotientGroup.quotientKerEquivRange (rightHom.comp σ.range.subtype)).toEquiv
  let S : InfranilPresentation s.model s.Group J Y :=
    { affineGroup := σ.range, diffeomorph := e.trans eY }
  exact ⟨s, hnil, S, hindex⟩

end ContinuousLinearMap
