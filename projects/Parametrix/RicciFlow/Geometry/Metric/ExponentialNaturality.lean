/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Exponential.Intrinsic.Agreement
import DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.Smoothness
import DifferentialGeometry.Geometry.Geodesic.Naturality.PullbackCross
import DifferentialGeometry.Geometry.Metric.Completeness

/-!
# The actual exponential map under a change of manifold model

A complete source metric provides a genuine global geodesic. Its image under
an actual metric pullback is identified with the target maximal geodesic by
its initial position and velocity. This preserves the canonical exponential
map across different normed model spaces.
-/

set_option autoImplicit false
noncomputable section
open Bundle Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped ContDiff Manifold
namespace RicciFlow.Geometry.Metric
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A complete actual metric supplies a global smooth geodesic with the
specified velocity and the actual canonical exponential as its time-one value. -/
theorem exists_global_geodesic_expMap [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (p : M) (v : TangentSpace I p) :
    ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ γ ∧ IsGeodesic g γ ∧
      γ 0 = p ∧ (mfderiv 𝓘(ℝ, ℝ) I γ 0 1 : E) = (v : E) ∧
      γ 1 = expMap g p v := by
  let : IsManifold I 1 M := IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : PseudoEMetricSpace M := (EMetricSpace.ofRiemannianMetric I M).toPseudoEMetricSpace
  let : CompleteSpace M := hg.complete
  have hEnorm : IsMetricNorm (I := I) (M := M) g :=
    fun x w => tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x w
  refine ⟨intrinsicGeodesic g hEnorm p v, intrinsicGeodesic_contMDiff g hEnorm p v,
    intrinsicGeodesic_isGeodesic g hEnorm p v, intrinsicGeodesic_zero g hEnorm p v,
    intrinsicGeodesic_mfderiv_zero g hEnorm p v, ?_⟩
  rw [expMap_eq_expMapIntrinsic g hEnorm p]
  rfl

variable {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]

/-- Naturality of the actual exponential map across arbitrary normed models.
Completeness is required only for the actual source pullback metric. -/
theorem expMap_pullbackCross [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric J N) (Φ : M ≃ₘ⟮I, J⟯ N)
    (hg : RiemannianMetricComplete (Diffeomorph.pullbackMetricCross g Φ))
    (p : M) (v : TangentSpace I p) :
    Φ (expMap (Diffeomorph.pullbackMetricCross g Φ) p v) =
      expMap g (Φ p) (mfderiv I J Φ p v) := by
  obtain ⟨γ, hγ, hgeo, h0, hv, h1⟩ :=
    exists_global_geodesic_expMap (Diffeomorph.pullbackMetricCross g Φ) hg p v
  let δ : ℝ → N := fun t => Φ (γ t)
  have hδ : ContMDiff 𝓘(ℝ, ℝ) J ∞ δ := Φ.contMDiff.comp hγ
  have hδgeo : IsGeodesic g δ := geodesic_mapCross g Φ γ hγ hgeo
  have hδ0 : δ 0 = Φ p := congrArg Φ h0
  have hδv : (mfderiv 𝓘(ℝ, ℝ) J δ 0 1 : F) = (mfderiv I J Φ p v : F) := by
    have hc := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := I) (I'' := J)
      (g := (Φ : M → N)) (f := γ) (x := 0)
      (Φ.contMDiff.mdifferentiable (by simp) (γ 0)) (hγ.mdifferentiable (by simp) 0) (1 : ℝ)
    have heq : (mfderiv 𝓘(ℝ, ℝ) J δ 0 1 : F) =
        (mfderiv I J Φ (γ 0) (mfderiv 𝓘(ℝ, ℝ) I γ 0 1) : F) := hc
    erw [heq, hv, h0]
  have hinit : IsGeodesicOnWithInitial g δ univ (Φ p) (mfderiv I J Φ p v) := by
    refine ⟨velocityLift (I := J) δ, velocityLift_proj (I := J) δ, ?_, ?_⟩
    · apply TotalSpace.ext hδ0
      exact heq_of_eq hδv
    · exact isMIntegralCurveOn_velocityLift g isOpen_univ
        (hδgeo.isGeodesicOn univ) hδ.continuous.continuousOn
  let : T2Space (TangentBundle J N) := inferInstance
  have heq := maximalGeodesic_eqOn g isOpen_univ isPreconnected_univ (mem_univ _) hinit
  change Φ (expMap (Diffeomorph.pullbackMetricCross g Φ) p v) =
    maximalGeodesic g (Φ p) (mfderiv I J Φ p v) 1
  rw [heq (mem_univ 1), ← h1]

end RicciFlow.Geometry.Metric
