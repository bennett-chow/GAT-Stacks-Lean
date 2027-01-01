/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Geometry.Operator.Gradient.PullbackAt
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! # The same actual calibrated potential across a local metric overlap -/

noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy.Closing
variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
  [IsManifold I ∞ M] [IsManifold J ∞ N] in
private theorem target_germ_from_source_germ
    {φ : M → N} {x : M} (hφ : IsLocalDiffeomorphAt I J ∞ φ x)
    {u : M → ℝ} {v : N → ℝ} (germ : u =ᶠ[𝓝 x] (v ∘ φ)) :
    v =ᶠ[𝓝 (φ x)] (u ∘ hφ.localInverse) := by
  have back : hφ.localInverse (φ x) = x :=
    hφ.localInverse_left_inv hφ.localInverse_mem_target
  have limit : Tendsto hφ.localInverse (𝓝 (φ x)) (𝓝 x) := by
    simpa only [back] using hφ.continuousAt_localInverse.tendsto
  filter_upwards [germ.comp_tendsto limit, hφ.localInverse_eventuallyEq_right]
    with y hy right
  have rightValue : φ (hφ.localInverse y) = y := right
  change v y = u (hφ.localInverse y)
  simpa only [Function.comp_apply, rightValue] using hy.symm

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
  [IsManifold I ∞ M] [IsManifold J ∞ N] in
/-- Smooth source germs give smooth target germs through the actual local
inverse. No regularity of the target field is assumed on the model overlap. -/
theorem contMDiffAt_target_of_local_diffeomorph_source_germ
    {φ : M → N} {x : M} (hφ : IsLocalDiffeomorphAt I J ∞ φ x)
    {u : M → ℝ} {v : N → ℝ} (germ : u =ᶠ[𝓝 x] (v ∘ φ))
    (hu : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ u x) :
    ContMDiffAt J 𝓘(ℝ, ℝ) ∞ v (φ x) := by
  have back : hφ.localInverse (φ x) = x :=
    hφ.localInverse_left_inv hφ.localInverse_mem_target
  have source : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ u (hφ.localInverse (φ x)) := by
    simpa only [back] using hu
  exact (target_germ_from_source_germ hφ germ).contMDiffAt_iff.mpr
    (source.comp (φ x) hφ.contMDiffAt_localInverse)

/-- The source regular potential supplies both differentiability and the
calibrated gradient bound on the model overlap. The actual function germ, age,
normalization and evaluation point are preserved. Target differentiability is
proved through the genuine local inverse rather than assumed. -/
theorem calibration_transport_of_local_metric_overlap
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    {φ : M → N} {x : M} (hφ : IsLocalDiffeomorphAt I J ∞ φ x)
    (hinner : ∀ v w : TangentSpace I x,
      g.inner x v w = h.inner (φ x) (mfderiv I J φ x v) (mfderiv I J φ x w))
    {u : M → ℝ} {v : N → ℝ} (germ : u =ᶠ[𝓝 x] (v ∘ φ))
    (hu : MDifferentiableAt I 𝓘(ℝ, ℝ) u x) {τ W : ℝ}
    (bound : τ * normGradSqFun g u x ≤ u x - W) :
    MDifferentiableAt J 𝓘(ℝ, ℝ) v (φ x) ∧
      τ * normGradSqFun h v (φ x) ≤ v (φ x) - W := by
  have back : hφ.localInverse (φ x) = x :=
    hφ.localInverse_left_inv hφ.localInverse_mem_target
  have targetGerm := target_germ_from_source_germ hφ germ
  have sourceDiff : MDifferentiableAt I 𝓘(ℝ, ℝ) u (hφ.localInverse (φ x)) := by
    simpa only [back] using hu
  have compDiff := sourceDiff.comp (φ x) (hφ.mdifferentiableAt_localInverse (by simp))
  have hv : MDifferentiableAt J 𝓘(ℝ, ℝ) v (φ x) :=
    (targetGerm.mdifferentiableAt_iff (𝕜 := ℝ) (I := J) (I' := 𝓘(ℝ, ℝ))).2 compDiff
  have derivative : mfderiv I 𝓘(ℝ, ℝ) u x =
      mfderiv I 𝓘(ℝ, ℝ) (v ∘ φ) x := germ.mfderiv_eq
  have normSame : normGradSqFun g u x = normGradSqFun g (v ∘ φ) x := by
    simp only [normGradSqFun_def, gradFun_def, derivative]
  have surjective : Function.Surjective (mfderiv I J φ x) :=
    (hφ.mfderivToContinuousLinearEquiv (by simp)).surjective
  have normPull := normGradSqFun_comp_of_pullback_inner g h
    (hφ.mdifferentiableAt (by simp)) hinner surjective hv
  refine ⟨hv, ?_⟩
  rw [normSame, normPull] at bound
  simpa only [Function.comp_apply, germ.self_of_nhds] using bound

end RicciFlow.VolumeDichotomy.Closing
