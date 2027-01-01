/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Exponential.Intrinsic.Agreement
import DifferentialGeometry.Geometry.Exponential.Intrinsic.Velocity
import DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.Smoothness
import DifferentialGeometry.Geometry.Geodesic.Naturality.PullbackCross
import DifferentialGeometry.Geometry.Metric.Completeness

/-! # Actual exponential maps under a change of smooth model -/

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Geodesic
namespace RicciFlow.Geometry.Exponential
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M F HN N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NeZero (Module.finrank ℝ F)] [TopologicalSpace HN]
  {J : ModelWithCorners ℝ F HN} [J.Boundaryless]
  [TopologicalSpace N] [ChartedSpace HN N] [IsManifold J ∞ N] [T2Space N] [CompactSpace N]

/-- The actual exponential is natural under the genuine pullback metric,
including different normed models. Compactness supplies complete geodesics. -/
theorem expMap_pullbackMetricCross (h : SmoothRiemannianMetric J N)
    (Φ : M ≃ₘ⟮I, J⟯ N) (p : M) (v : TangentSpace I p) :
    Φ (expMap (Diffeomorph.pullbackMetricCross h Φ) p v) =
      expMap h (Φ p) (mfderiv I J Φ p v) := by
  let g := Diffeomorph.pullbackMetricCross h Φ
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : CompleteSpace F := FiniteDimensional.complete ℝ F
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : TopologicalSpace.MetrizableSpace N := Manifold.metrizableSpace J N
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let sourceMetric : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : PseudoEMetricSpace M := sourceMetric.toPseudoEMetricSpace
  let : @CompleteSpace M sourceMetric.toUniformSpace :=
    (RiemannianMetricComplete.of_compact g).complete
  have hNg : IsMetricNorm (I := I) g :=
    fun x w => tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x w
  let γ := intrinsicGeodesic g hNg p v
  have hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ := intrinsicGeodesic_contMDiff g hNg p v
  have hgeo : IsGeodesic g γ := intrinsicGeodesic_isGeodesic g hNg p v
  have hzero : γ 0 = p := intrinsicGeodesic_zero g hNg p v
  have hvel : (mfderiv 𝓘(ℝ, ℝ) I γ 0 1 : E) = (v : E) :=
    intrinsicGeodesic_mfderiv_zero g hNg p v
  let : RiemannianBundle (fun x : N => TangentSpace J x) := ⟨h.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle F (fun x : N => TangentSpace J x) :=
    ⟨h.inner, h.contMDiff.continuous, fun _ _ _ => rfl⟩
  let targetMetric : EMetricSpace N := EMetricSpace.ofRiemannianMetric J N
  let : PseudoEMetricSpace N := targetMetric.toPseudoEMetricSpace
  let : @CompleteSpace N targetMetric.toUniformSpace :=
    (RiemannianMetricComplete.of_compact h).complete
  have hNh : IsMetricNorm (I := J) h :=
    fun x w => tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := J) h x w
  rw [expMap_eq_expMapIntrinsic g hNg p, expMap_eq_expMapIntrinsic h hNh (Φ p)]
  apply geo_end_eq_intr h hNh (Φ p) (mfderiv I J Φ p v)
    (Γ := fun t => Φ (γ t)) (Φ.continuous.comp hγ.continuous).continuousOn
    ((geodesic_mapCross h Φ γ hγ hgeo).isGeodesicOn _)
    (congrArg Φ hzero)
  have hc := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := I) (I'' := J)
    (g := (Φ : M → N)) (f := γ) (x := 0)
    (Φ.contMDiff.mdifferentiable (by simp) (γ 0)) (hγ.mdifferentiable (by simp) 0) (1 : ℝ)
  change (mfderiv 𝓘(ℝ, ℝ) J (fun t => Φ (γ t)) 0 1 : F) = _
  have he : (mfderiv 𝓘(ℝ, ℝ) J (fun t => Φ (γ t)) 0 1 : F) =
      (mfderiv I J Φ (γ 0) (mfderiv 𝓘(ℝ, ℝ) I γ 0 1) : F) := hc
  erw [he, hvel, hzero]

end RicciFlow.Geometry.Exponential
