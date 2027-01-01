/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.LiftDistance
import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper
import DifferentialGeometry.Geometry.Metric.Family.DistanceContinuity

/-! # Compact trapping of all partial lifts from a complete reference metric

The actual lower differential bound and compactness of the base time interval
give a uniform distance bound on every partial lift. Hopf--Rinow is applied only
to the supplied smooth complete source metric. No completeness assertion for
a rough pullback metric is needed.
-/

noncomputable section
open Set Bundle
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Geometry
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {J : ModelWithCorners ℝ F H'}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

set_option backward.isDefEq.respectTransparency false in
/-- One actual compact set contains the endpoint of every partial continuous
lift starting at x0. The set is constructed from the complete smooth reference
metric, rather than supplied as an assumption to continuation. -/
theorem exists_compact_lift_fence_of_tangent_bound
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (h : SmoothRiemannianMetric J N) {F : M → N}
    (hF : IsLocalDiffeomorph I J 1 F) {C : ℝ} (hC : 0 ≤ C)
    (hlower : ∀ x : M, ∀ v : TangentSpace I x,
      Real.sqrt (g.inner x v v) ≤ C * Real.sqrt
        (h.inner (F x) (mfderiv I J F x v) (mfderiv I J F x v)))
    {γ : ℝ → N} (hγ : ContMDiff 𝓘(ℝ, ℝ) J 1 γ) (x0 : M) (a b : ℝ) :
    ∃ K : Set M, IsCompact K ∧
      ∀ t ∈ Icc a b, ∀ η : ℝ → M,
        ContinuousOn η (Icc a t) → η a = x0 → EqOn (F ∘ η) γ (Icc a t) → η t ∈ K := by
  have hquad : Continuous (metricTimeBundleQuad (fun _ : ℝ => h) ({0} : Set ℝ)) :=
    (metricQuad_cont h).comp continuous_snd
  obtain ⟨S, hS, hbound⟩ := exists_sqrt_inner_mfderivWithin_le_of_isCompact
    (fun _ : ℝ => h) (isCompact_singleton (x := (0 : ℝ))) hquad
    (hγ.contMDiffOn (s := Set.univ)) uniqueDiffOn_univ (subset_univ (Icc a b)) isCompact_Icc
  have hS0 : 0 ≤ S := zero_le_one.trans hS
  let K : Set M := {x | riemannianEDistOf g x0 x ≤ ENNReal.ofReal (C * S * (b - a))}
  refine ⟨K, hg.closedEBall_isCompact x0 _, ?_⟩
  intro t ht η hη hstart heq
  have hs : ∀ s ∈ Ioo a t, Real.sqrt (h.inner (γ s)
      (mfderiv 𝓘(ℝ, ℝ) J γ s 1) (mfderiv 𝓘(ℝ, ℝ) J γ s 1)) ≤ S := by
    intro s hs
    simpa only [mfderivWithin_univ, norm_one, mul_one] using
      hbound 0 (mem_singleton 0) s ⟨hs.1.le, hs.2.le.trans ht.2⟩ (1 : ℝ)
  have hd := riemannianEDistOf_lift_le_of_tangent_bound g h hF ht.1
    hγ.contMDiffOn hη heq hC hS0 hlower hs
  change riemannianEDistOf g x0 (η t) ≤ _
  rw [hstart] at hd
  exact hd.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (by linarith [ht.2] : t - a ≤ b - a) (mul_nonneg hC hS0)))

end DifferentialGeometry.Geometry
