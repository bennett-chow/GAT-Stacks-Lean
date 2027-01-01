/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.Manifold.LocalDiffeomorph.LiftRegularity
import DifferentialGeometry.Geometry.Metric.CurveSpeed

/-! # Distance control of an actual lift from a lower differential bound

A continuous lift becomes C1 by local inverse branches. The chain rule then
transfers the base speed bound to the reference metric on the source. No
global inverse, complete lift, or compact trapping set is assumed.
-/

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

set_option backward.isDefEq.respectTransparency false in
/-- A lower bound for the actual differential controls every continuous partial
lift of a bounded-speed C1 path, with the same reference metrics. -/
theorem riemannianEDistOf_lift_le_of_tangent_bound
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    {F : M → N} (hF : IsLocalDiffeomorph I J 1 F)
    {γ : ℝ → N} {η : ℝ → M} {a b C S : ℝ} (hab : a ≤ b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) J 1 γ (Icc a b))
    (hη : ContinuousOn η (Icc a b)) (heq : EqOn (F ∘ η) γ (Icc a b))
    (hC : 0 ≤ C) (hS : 0 ≤ S)
    (hlower : ∀ x : M, ∀ v : TangentSpace I x,
      Real.sqrt (g.inner x v v) ≤ C * Real.sqrt
        (h.inner (F x) (mfderiv I J F x v) (mfderiv I J F x v)))
    (hspeed : ∀ t ∈ Ioo a b, Real.sqrt (h.inner (γ t)
      (mfderiv 𝓘(ℝ, ℝ) J γ t 1) (mfderiv 𝓘(ℝ, ℝ) J γ t 1)) ≤ S) :
    riemannianEDistOf g (η a) (η b) ≤ ENNReal.ofReal (C * S * (b - a)) := by
  have hηdiff := hF.contMDiffOn_lift hγ hη heq
  have hs : ∀ t ∈ Ioo a b, Real.sqrt (g.inner (η t)
      (mfderiv 𝓘(ℝ, ℝ) I η t 1) (mfderiv 𝓘(ℝ, ℝ) I η t 1)) ≤ C * S := by
    intro t ht
    have het : (F ∘ η) =ᶠ[𝓝 t] γ :=
      Filter.eventuallyEq_of_mem (Icc_mem_nhds ht.1 ht.2) heq
    have hdη := (hηdiff.contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt one_ne_zero
    have hd := mfderiv_comp_apply t ((hF (η t)).contMDiffAt.mdifferentiableAt one_ne_zero)
      hdη (1 : ℝ)
    have hdγ := het.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := J)
    change mfderiv 𝓘(ℝ, ℝ) J (F ∘ η) t = mfderiv 𝓘(ℝ, ℝ) J γ t at hdγ
    have hb := hlower (η t) (mfderiv 𝓘(ℝ, ℝ) I η t 1)
    rw [← hd, hdγ] at hb
    have hx := heq ⟨ht.1.le, ht.2.le⟩
    change F (η t) = γ t at hx
    rw [hx] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (hspeed t ht) hC)
  simpa only [ENNReal.ofReal_mul (mul_nonneg hC hS)] using
    riemannianEDistOf_le_of_curve_speed_bound g hab hηdiff hs

end DifferentialGeometry.Geometry
