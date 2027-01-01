/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Geometry.Manifold.SmoothEmbedding
import DifferentialGeometry.Geometry.Metric.ModelChange
import DifferentialGeometry.Geometry.Metric.Construction.Immersion
import DifferentialGeometry.Topology.Manifold.ImmersionCriterion

/-! # The same embedding and induced metric after tangent-model transport -/

noncomputable section
open Manifold DifferentialGeometry
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Manifold ContDiff

namespace RicciFlow.Geometry.Metric
variable {E F A : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {J : ModelWithCorners ℝ A H'} [J.Boundaryless]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T2Space N]

omit [FiniteDimensional ℝ E] [T2Space M] [T2Space N] in
/-- Changing the source tangent model preserves the same smooth embedding as a
map of underlying spaces. -/
theorem isSmoothEmbedding_transContinuousLinearEquiv_source
    {f : M → N} (hf : IsSmoothEmbedding I J ∞ f) (e : E ≃L[ℝ] F) :
    IsSmoothEmbedding (I.transContinuousLinearEquiv e) J ∞ f := by
  let d := (ContinuousLinearEquiv.toTransContinuousLinearEquiv (n := ∞) I M e).symm
  have hs : ContMDiff (I.transContinuousLinearEquiv e) J ∞ f :=
    hf.contMDiff.comp d.contMDiff
  refine ⟨isImmersion_of_injective_mfderiv (by simp) hs ?_, hf.isEmbedding⟩
  intro x
  have hd := mfderiv_comp x (hf.contMDiff.mdifferentiableAt (by simp))
    (d.contMDiff.mdifferentiableAt (by simp))
  change mfderiv (I.transContinuousLinearEquiv e) J f x =
    (mfderiv I J f x).comp (mfderiv (I.transContinuousLinearEquiv e) I id x) at hd
  rw [hd, DifferentialGeometry.Manifold.mfderiv_id_transContinuousLinearEquiv]
  exact (hf.isImmersion.mfderiv_injective (by simp) x).comp e.symm.injective

omit [T2Space N] in
/-- The transported metric is exactly the metric induced by the same embedding,
now viewed in the transported source model. -/
theorem immersionInducedMetric_transContinuousLinearEquiv
    (g : SmoothRiemannianMetric J N) {f : M → N}
    (hf : IsSmoothEmbedding I J ∞ f) (e : E ≃L[ℝ] F) :
    (immersionInducedMetric g hf.isImmersion).transContinuousLinearEquiv e =
      immersionInducedMetric g
        (isSmoothEmbedding_transContinuousLinearEquiv_source hf e).isImmersion := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [SmoothRiemannianMetric.transContinuousLinearEquiv_inner]
  change g.inner (f x) (mfderiv I J f x (e.symm v))
    (mfderiv I J f x (e.symm w)) =
    g.inner (f x) (mfderiv (I.transContinuousLinearEquiv e) J f x v)
      (mfderiv (I.transContinuousLinearEquiv e) J f x w)
  let d := (ContinuousLinearEquiv.toTransContinuousLinearEquiv (n := ∞) I M e).symm
  have hd := mfderiv_comp x (hf.contMDiff.mdifferentiableAt (by simp))
    (d.contMDiff.mdifferentiableAt (by simp))
  change mfderiv (I.transContinuousLinearEquiv e) J f x =
    (mfderiv I J f x).comp (mfderiv (I.transContinuousLinearEquiv e) I id x) at hd
  rw [DifferentialGeometry.Manifold.mfderiv_id_transContinuousLinearEquiv] at hd
  rw [hd]
  rfl
end RicciFlow.Geometry.Metric
