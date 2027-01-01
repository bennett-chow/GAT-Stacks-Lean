/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.CoframeMetric

/-! # Constant coefficient isometries preserve the actual coframe metric

Postcomposition preserves bundle smoothness. An orthogonal change of the
coefficient space, in particular negation, leaves the metric exactly equal.
-/

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
namespace DifferentialGeometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
section Smooth
variable {L F : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Postcomposing a smooth coframe by a constant continuous linear equivalence
is smooth in the actual Hom bundle. -/
theorem contMDiff_coframe_postcomp
    (omega : ∀ x : M, TangentSpace I x ≃L[ℝ] L)
    (homega : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] L)) ∞
      (fun x => (⟨x, (omega x).toContinuousLinearMap⟩ : TotalSpace (E →L[ℝ] L)
        (fun x => TangentSpace I x →L[ℝ] L)))) (A : L ≃L[ℝ] F) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] F)) ∞
      (fun x => (⟨x, ((omega x).trans A).toContinuousLinearMap⟩ : TotalSpace (E →L[ℝ] F)
        (fun x => TangentSpace I x →L[ℝ] F))) := by
  have hA : ContMDiff I (I.prod 𝓘(ℝ, L →L[ℝ] F)) ∞
      (fun x : M => (⟨x, A.toContinuousLinearMap⟩ : TotalSpace (L →L[ℝ] F)
        (fun _ : M => L →L[ℝ] F))) := by
    intro x
    rw [contMDiffAt_hom_bundle]
    refine ⟨contMDiffAt_id, ?_⟩
    simpa only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
      Trivial.continuousLinearMapAt_trivialization, Trivial.symmL_trivialization,
      ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id] using
      (contMDiffAt_const : ContMDiffAt I 𝓘(ℝ, L →L[ℝ] F) ∞
        (fun _ : M => A.toContinuousLinearMap) x)
  exact hA.clm_bundle_comp homega
end Smooth

variable [FiniteDimensional ℝ E] [T2Space M]
  {L F : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Constant orthogonal coefficient changes leave the actual smooth metric
identical, including when the coefficient spaces differ. -/
theorem SmoothRiemannianMetric.ofCoframe_postcomp_linearIsometryEquiv
    (omega : ∀ x : M, TangentSpace I x ≃L[ℝ] L)
    (homega : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] L)) ∞
      (fun x => (⟨x, (omega x).toContinuousLinearMap⟩ : TotalSpace (E →L[ℝ] L)
        (fun x => TangentSpace I x →L[ℝ] L)))) (A : L ≃ₗᵢ[ℝ] F) :
    SmoothRiemannianMetric.ofCoframe (fun x => (omega x).trans A.toContinuousLinearEquiv)
      (contMDiff_coframe_postcomp omega homega A.toContinuousLinearEquiv) =
        SmoothRiemannianMetric.ofCoframe omega homega := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  exact A.inner_map_map (omega x v) (omega x w)

end DifferentialGeometry
