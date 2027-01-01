/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.EndpointPullback
import RicciFlow.Geometry.Metric.Family.VolumeRateNaturality
import RicciFlow.Geometry.Metric.Family.TimeCoefficients
import DifferentialGeometry.Analysis.Integration.Measure.PullbackCross
import DifferentialGeometry.Geometry.Operator.Laplacian.Pullback
import DifferentialGeometry.Geometry.Metric.PullbackCompleteness

/-!
# Actual metric geometry under a linear change of manifold model

A continuous linear equivalence changes the model vector space while the
underlying manifold and charted space stay fixed. The actual pulled-back
metric has the same volume, distance, scalar Laplacian and endpoint-safe
volume rate, and retains the original local metric-extension hypothesis.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open scoped ContDiff Topology Manifold
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving
namespace RicciFlow.Geometry.Metric
variable {E F H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] in
/-- A linear change of model preserves absence of boundary. -/
theorem boundaryless_modelChange [I.Boundaryless] (e : E ≃L[ℝ] F) :
    (I.transContinuousLinearEquiv e).Boundaryless := by
  constructor
  rw [I.transContinuousLinearEquiv_range, I.range_eq_univ, image_univ]
  exact e.surjective.range_eq

/-- The actual metric in the new model, using the identity diffeomorphism of
underlying manifolds. The norm on the original model is never replaced. -/
def modelChangeMetric (e : E ≃L[ℝ] F) (g : SmoothRiemannianMetric I M) :
    SmoothRiemannianMetric (I.transContinuousLinearEquiv e) M :=
  Diffeomorph.pullbackMetricCross g (e.toTransContinuousLinearEquiv I M).symm

/-- Pulling the changed metric back by the inverse identity recovers the
original bundled metric exactly. -/
theorem modelChangeMetric_pullback (e : E ≃L[ℝ] F) (g : SmoothRiemannianMetric I M) :
    Diffeomorph.pullbackMetricCross (modelChangeMetric e g)
      (e.toTransContinuousLinearEquiv I M) = g := by
  let Φ : M ≃ₘ⟮I, I.transContinuousLinearEquiv e⟯ M :=
    e.toTransContinuousLinearEquiv I M
  have h : Diffeomorph.pullbackMetricCross g Φ.symm = modelChangeMetric e g := rfl
  exact (Diffeomorph.pullbackMetricCross_symm_eq_iff (Φ := Φ.symm)).mp h

/-- The canonical actual Riemannian measure is unchanged by the linear model change. -/
theorem modelChangeMetric_volume [I.Boundaryless] [SigmaCompactSpace M]
    (e : E ≃L[ℝ] F) (g : SmoothRiemannianMetric I M) :
    riemannianVolumeMeasure (I := I.transContinuousLinearEquiv e) (M := M)
      (modelChangeMetric e g) = riemannianVolumeMeasure (I := I) (M := M) g := by
  let := boundaryless_modelChange (I := I) e
  have h := riemannianVolumeMeasure_pullback_cross g (e.toTransContinuousLinearEquiv I M).symm
  change riemannianVolumeMeasure (I := I.transContinuousLinearEquiv e) (M := M)
    (modelChangeMetric e g) = Measure.map (id : M → M) _ at h
  simpa only [Measure.map_id] using h

omit [FiniteDimensional ℝ E] in
/-- The actual metric distance is unchanged, including infinite distances. -/
theorem modelChangeMetric_edist (e : E ≃L[ℝ] F) (g : SmoothRiemannianMetric I M) (x y : M) :
    riemannianEDistOf (modelChangeMetric e g) x y = riemannianEDistOf g x y :=
  riemannianEDistOf_pullbackMetricCross g (e.toTransContinuousLinearEquiv I M).symm x y

/-- The actual scalar Laplacian of a twice differentiable scalar function is
unchanged, with no Euclidean assumption on either original model norm. -/
theorem modelChangeMetric_laplacian [I.Boundaryless]
    (e : E ≃L[ℝ] F) (g : SmoothRiemannianMetric I M) {f : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f x) :
    laplacian (LeviCivita (modelChangeMetric e g)) (modelChangeMetric e g) f x =
      laplacian (LeviCivita g) g f x := by
  let := boundaryless_modelChange (I := I) e
  exact laplacian_pullbackCross g (e.toTransContinuousLinearEquiv I M).symm hf

omit [FiniteDimensional ℝ E] in
/-- The original local endpoint extension hypothesis survives the actual
linear change of model on the same nondegenerate slab. -/
theorem modelChangeMetric_locallySmooth [I.Boundaryless]
    (e : E ≃L[ℝ] F) {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ}
    (hab : a < b) (hg : MetricFamilyLocallySmoothOn g a b) :
    MetricFamilyLocallySmoothOn (fun t => modelChangeMetric e (g t)) a b := by
  let := boundaryless_modelChange (I := I) e
  apply Family.locallySmoothOn_of_pullback_inner g hab hg
    (fun t => modelChangeMetric e (g t)) (e.toTransContinuousLinearEquiv I M).symm
    (e.toTransContinuousLinearEquiv I M).symm.contMDiff
  intro t _ x v w
  exact Diffeomorph.pullbackMetricCross_inner (g t)
    (e.toTransContinuousLinearEquiv I M).symm x v w

/-- The actual endpoint-safe volume rate is unchanged at both outer faces
as well as the interior of the original slab. -/
theorem modelChangeMetric_volumeRate
    (e : E ≃L[ℝ] F) {g : ℝ → SmoothRiemannianMetric I M} {a b t : ℝ}
    (hab : a < b) (hg : MetricFamilyLocallySmoothOn g a b) (ht : t ∈ Icc a b) (x : M) :
    volumeRateWithin (fun r => modelChangeMetric e (g r)) a b t x =
      volumeRateWithin g a b t x := by
  let Φ : M ≃ₘ⟮I.transContinuousLinearEquiv e, I⟯ M :=
    (e.toTransContinuousLinearEquiv I M).symm
  let L := Φ.mfderivToContinuousLinearEquiv (by simp : (∞ : WithTop ℕ∞) ≠ 0) x
  apply Family.volumeRateWithin_eq_of_fiber_equiv _ g ht hab x x L.toLinearEquiv
  · intro v w
    exact ((Family.LocallySmoothOn.contDiffOn_inner hg x v w).differentiableOn (by simp)) t ht
  · intro r _ v w
    have hL : (L : _ →L[ℝ] _) = mfderiv (I.transContinuousLinearEquiv e) I Φ x :=
      Φ.mfderivToContinuousLinearEquiv_coe (by simp)
    change (modelChangeMetric e (g r)).inner x v w = (g r).inner x (L v) (L w)
    rw [show L v = mfderiv (I.transContinuousLinearEquiv e) I Φ x v from
      congrArg (fun A : TangentSpace (I.transContinuousLinearEquiv e) x →L[ℝ]
        TangentSpace I x => A v) hL,
      show L w = mfderiv (I.transContinuousLinearEquiv e) I Φ x w from
        congrArg (fun A : TangentSpace (I.transContinuousLinearEquiv e) x →L[ℝ]
          TangentSpace I x => A w) hL]
    exact Diffeomorph.pullbackMetricCross_inner (g r) Φ x v w

end RicciFlow.Geometry.Metric
