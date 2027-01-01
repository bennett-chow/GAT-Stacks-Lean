/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.ModelChange
import RicciFlow.Geometry.Manifold.IdentityModel

/-!
# Actual slice geometry for identity changes of manifold model

These transport laws use the genuine diffeomorphism pullback metric. They
preserve the actual measure, differential operator and endpoint volume rate,
without assuming any kernel conclusion.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open scoped ContDiff Topology Manifold
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
namespace RicciFlow.Analysis.Heat.Evolving
variable {E F H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H}
  [I.Boundaryless] [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [IsManifold J ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] in
/-- The actual slice measure is unchanged under a metric pullback by an
identity diffeomorphism between different models of the same manifold. -/
theorem sliceVolume_identity_model_pullback
    (Φ : M ≃ₘ⟮J, I⟯ M) (hΦ : ∀ x, Φ x = x)
    (g : ℝ → SmoothRiemannianMetric I M) (t : ℝ) :
    sliceVolume (fun r => Diffeomorph.pullbackMetricCross (g r) Φ) t = sliceVolume g t := by
  have hinv : (Φ.symm : M → M) = id := by
    funext x
    have h := Φ.apply_symm_apply x
    simpa only [hΦ, id_eq] using h
  simpa only [sliceVolume, hinv, Measure.map_id] using
    riemannianVolumeMeasure_pullback_cross (g t) Φ

omit [CompactSpace M] in
/-- The actual slice Laplacian is unchanged on twice differentiable inputs. -/
theorem sliceLaplacian_identity_model_pullback
    (Φ : M ≃ₘ⟮J, I⟯ M) (hΦ : ∀ x, Φ x = x)
    (g : ℝ → SmoothRiemannianMetric I M) (t : ℝ) {f : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f x) :
    sliceLaplacian (fun r => Diffeomorph.pullbackMetricCross (g r) Φ) t f x =
      sliceLaplacian g t f x := by
  have hmap : (Φ : M → M) = id := funext hΦ
  have hf' : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f (Φ x) := by simpa only [hΦ] using hf
  simpa only [sliceLaplacian, hmap, Function.comp_id, id_eq] using
    laplacian_pullbackCross (g t) Φ hf'

omit [I.Boundaryless] [FiniteDimensional ℝ E] [CompactSpace M] in
/-- The original local endpoint metric witnesses survive an identity model pullback. -/
theorem MetricFamilyLocallySmoothOn.identity_model_pullback
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ}
    (hg : MetricFamilyLocallySmoothOn g a b) (hab : a < b)
    (Φ : M ≃ₘ⟮J, I⟯ M) :
    MetricFamilyLocallySmoothOn (fun r => Diffeomorph.pullbackMetricCross (g r) Φ) a b := by
  apply RicciFlow.Geometry.Metric.Family.locallySmoothOn_of_pullback_inner g hab hg
    (fun r => Diffeomorph.pullbackMetricCross (g r) Φ) Φ Φ.contMDiff
  intro r _ x v w
  exact Diffeomorph.pullbackMetricCross_inner (g r) Φ x v w

omit [I.Boundaryless] [J.Boundaryless] [CompactSpace M] in
/-- Endpoint volume rates are invariant under the actual identity metric pullback. -/
theorem volumeRateWithin_identity_model_pullback
    (Φ : M ≃ₘ⟮J, I⟯ M) (hΦ : ∀ x, Φ x = x)
    {g : ℝ → SmoothRiemannianMetric I M} {a b t : ℝ}
    (hg : MetricFamilyLocallySmoothOn g a b) (hab : a < b) (ht : t ∈ Icc a b) (x : M) :
    volumeRateWithin (fun r => Diffeomorph.pullbackMetricCross (g r) Φ) a b t x =
      volumeRateWithin g a b t x := by
  let L := Φ.mfderivToContinuousLinearEquiv (by simp : (∞ : WithTop ℕ∞) ≠ 0) x
  have h := RicciFlow.Geometry.Metric.Family.volumeRateWithin_eq_of_fiber_equiv
    (fun r => Diffeomorph.pullbackMetricCross (g r) Φ) g ht hab x (Φ x) L.toLinearEquiv
    (fun v w => by
      have hc := RicciFlow.Geometry.Metric.Family.LocallySmoothOn.contDiffOn_inner hg (Φ x) v w
      exact (hc.differentiableOn (by simp)) t ht) (by
      intro r _ v w
      have hL : (L : TangentSpace J x →L[ℝ] TangentSpace I (Φ x)) = mfderiv J I Φ x :=
        Φ.mfderivToContinuousLinearEquiv_coe (by simp)
      have hv := congrArg (fun A : TangentSpace J x →L[ℝ] TangentSpace I (Φ x) => A v) hL
      have hw := congrArg (fun A : TangentSpace J x →L[ℝ] TangentSpace I (Φ x) => A w) hL
      change L v = mfderiv J I Φ x v at hv
      change L w = mfderiv J I Φ x w at hw
      change (Diffeomorph.pullbackMetricCross (g r) Φ).inner x v w =
        (g r).inner (Φ x) (L v) (L w)
      rw [hv, hw]
      exact Diffeomorph.pullbackMetricCross_inner (g r) Φ x v w)
  simpa only [hΦ, id_eq] using h

end RicciFlow.Analysis.Heat.Evolving
