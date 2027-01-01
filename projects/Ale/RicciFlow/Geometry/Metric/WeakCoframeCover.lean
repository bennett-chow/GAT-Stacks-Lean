/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.NormalizedCoframeRealization
import RicciFlow.Geometry.Manifold.SmallCoframeCover

/-! # The actual nilpotent lattice cover of a normalized weak coframe

The weak coframe is realized in its actual smooth atlas, retaining the literal
C¹ identity with the original manifold. The same original coefficient bracket
then constructs the simply connected nilpotent covering group and its compact
left lattice quotient. The common realization charts remain available for
transporting original coframe symmetries to the new smooth atlas.
-/

noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry LieGroup
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Analysis.ODE
open scoped Topology ContDiff Manifold ENNReal
namespace ContinuousLinearMap
private local instance {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (s : LieAlgebra.OrderedIntegration L) : IsTopologicalGroup s.Group :=
  topologicalGroup_of_lieGroup s.model ∞
private local instance {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (s : LieAlgebra.OrderedIntegration L) : LocallyCompactSpace s.Group :=
  s.coordinates.diffeomorph.toHomeomorph.locallyCompactSpace_iff.mp inferInstance
private local instance {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (s : LieAlgebra.OrderedIntegration L) :
    LieGroup s.model (minSmoothness ℝ 3) s.Group :=
  LieGroup.of_le (n := ∞) (by simp)
private local instance {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (s : LieAlgebra.OrderedIntegration L) (Γ : Subgroup s.Group) :
    ContMDiffConstSMul s.model ∞ Γ s.Group :=
  ⟨fun a => contMDiff_mul_left (I := s.model) (n := ∞) (a := (a : s.Group))⟩
variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
  [FiniteDimensional ℝ L]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [MeasurableSpace P] [BorelSpace P] {μ : Measure P} [μ.IsAddHaarMeasure]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ P H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [PreconnectedSpace M]

/-- A normalized compact weak Lie coframe with small bracket constructs its
actual smooth realization and simply connected nilpotent lattice cover. The
original and realized manifolds are related by the literal C¹ identity; the
original positive bracket, exact coframe pullback and quotient representatives
are preserved. -/
theorem exists_nilpotent_cover_of_small_normalized_weak_coframe
    (gOld : SmoothRiemannianMetric I M)
    (B : L →L[ℝ] L →L[ℝ] L)
    (hskew : ∀ u v, B u v = -B v u)
    (hjac : ∀ u v w, B (B u v) w + B (B v w) u + B (B w u) v = 0)
    (omega : ∀ x : M, TangentSpace I x ≃L[ℝ] L)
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
      (InnerProductSpace.operatorExpRadius (Module.finrank ℝ L) / 64)) (p₀ : M) :
    ∃ f : M → PartialDiffeomorph I 𝓘(ℝ, L) M L 1,
    ∃ hp : ∀ p, p ∈ (f p).source,
      let _ := chartedSpaceOfOpenCover (fun p => (f p).toOpenPartialHomeomorph)
        (fun p => ⟨p, hp p⟩)
      ∃ hsm : IsManifold 𝓘(ℝ, L) ∞ M,
      let _ := hsm
      ∃ omegaNew : ∀ x : M, TangentSpace 𝓘(ℝ, L) x ≃L[ℝ] L,
      ∃ hcoframe : ContMDiff 𝓘(ℝ, L) ((𝓘(ℝ, L)).prod 𝓘(ℝ, L →L[ℝ] L)) ∞
        (fun x => (⟨x, (omegaNew x).toContinuousLinearMap⟩ : Bundle.TotalSpace (L →L[ℝ] L)
          (fun x => TangentSpace 𝓘(ℝ, L) x →L[ℝ] L))),
      ∃ eId : Diffeomorph I 𝓘(ℝ, L) M M 1,
        (eId : M → M) = id ∧ (eId.symm : M → M) = id ∧
        (∀ x : M, (omegaNew x).toContinuousLinearMap.comp
          (mfderiv I 𝓘(ℝ, L) (id : M → M) x) = (omega x).toContinuousLinearMap) ∧
        (∀ x y, riemannianEDistOf (SmoothRiemannianMetric.ofCoframe omegaNew hcoframe)
          x y ≤ ENNReal.ofReal 2) ∧
        (∃ c : M → PartialDiffeomorph 𝓘(ℝ, L) 𝓘(ℝ, L) M L ∞,
        ∃ theta : L → L →L[ℝ] L,
          (∀ x : M, x ∈ (c x).source) ∧ ContDiff ℝ ∞ theta ∧ theta 0 = 1 ∧
          (∀ i, ∀ y ∈ (c i).target, (theta y).IsInvertible) ∧
          (∀ i, ∀ y ∈ (c i).source,
            (theta (c i y)).comp (mfderiv 𝓘(ℝ, L) 𝓘(ℝ, L) (c i) y) =
              (omegaNew y).toContinuousLinearMap) ∧
          ∀ y a b, fderiv ℝ theta y a b - fderiv ℝ theta y b a +
            B (theta y a) (theta y b) = 0) ∧
        letI := B.lieRingOfSkewJacobi hskew hjac
        letI := B.lieAlgebraOfSkewJacobi hskew hjac
        ∃ s : LieAlgebra.OrderedIntegration L,
          Group.IsNilpotent s.Group ∧ SimplyConnectedSpace s.Group ∧
            ∃ p : s.Group → M, ContMDiff s.model 𝓘(ℝ, L) ∞ p ∧
              IsLocalDiffeomorph s.model 𝓘(ℝ, L) ∞ p ∧ p 1 = p₀ ∧
              (∀ x : s.Group, ∀ v : TangentSpace s.model x,
                omegaNew (p x) (mfderiv s.model 𝓘(ℝ, L) p x v) =
                  s.tangentEquiv.symm (maurerCartan (I := s.model) x v)) ∧
              ∃ Γ : Subgroup s.Group,
                IsQuotientCoveringMap p Γ ∧ DiscreteTopology Γ ∧
                  ∃ hproper : ProperlyDiscontinuousSMul Γ s.Group,
                    let _ := hproper
                    CompactSpace (MulAction.orbitRel.Quotient Γ s.Group) ∧
                      ∃ e : MulAction.orbitRel.Quotient Γ s.Group ≃ₘ⟮s.model, 𝓘(ℝ, L)⟯ M,
                        ∀ x : s.Group, e (Quotient.mk (MulAction.orbitRel Γ s.Group) x) = p x := by
  let _ : CompleteSpace L := FiniteDimensional.complete ℝ L
  obtain ⟨f, hp, hreal⟩ := exists_normalized_smooth_complete_realization
    gOld B hskew hjac omega homega hweak hmetric hdiam
  refine ⟨f, hp, ?_⟩
  let cover (x : M) : ∃ p, x ∈ (f p).source := ⟨x, hp x⟩
  let _ := chartedSpaceOfOpenCover (fun p => (f p).toOpenPartialHomeomorph) cover
  obtain ⟨hsm, hrest⟩ := hreal
  let _ := hsm
  obtain ⟨omegaNew, hcoframe, _, hdist, _, _, hcomplete, hrel, c, theta,
    hsource, htheta, hzero, hinverse, hchart, hMC⟩ := hrest
  obtain ⟨eId, heId, heIdi⟩ := exists_identity_diffeomorph_of_partialDiffeomorph_cover f cover
  refine ⟨hsm, omegaNew, hcoframe, eId, heId, heIdi, hrel, hdist,
    ⟨c, theta, hsource, htheta, hzero, hinverse, hchart, hMC⟩, ?_⟩
  exact exists_nilpotent_cover_of_small_complete_coframe B hskew hjac c
    (fun x => ⟨x, hsource x⟩) theta htheta omegaNew hcoframe hinverse hchart
    (fun _ y _ a b => hMC y a b) hcomplete hsmall hdist p₀

end ContinuousLinearMap
