/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.TrajectoryEnergy
import RicciFlow.Geometry.Metric.FieldEnergy
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Measurability and integrability of actual flow length and action

Joint flow smoothness gives continuous dependence of both time integrals
on the initial point. Compact support bounds the actual field energy,
which gives integrable action for any finite initial measure. The proved
pointwise length/action inequality then gives square-integrable length.
No uniformity of the compact-support bound across source slices is asserted.
-/

noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
/-- Actual flow action depends continuously on its initial point. -/
theorem continuous_compactSupportTrajectory_action
    (h : SmoothRiemannianMetric I M)
    (v : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hsupp : IsCompact (tsupport (v : (x : M) → TangentSpace I x))) (L : ℝ) :
    Continuous (fun x => ∫ s in (0 : ℝ)..L,
      h.inner (_root_.Diffeomorph.compactSupportTrajectories v v.contMDiff hsupp x s)
        (v (_root_.Diffeomorph.compactSupportTrajectories v v.contMDiff hsupp x s))
        (v (_root_.Diffeomorph.compactSupportTrajectories v v.contMDiff hsupp x s))) := by
  have hj := (DifferentialGeometry.Geometry.Metric.contMDiff_metric_inner h v v).continuous.comp
    ((_root_.Diffeomorph.contMDiff_compactSupportFlow v v.contMDiff hsupp).continuous.comp
      continuous_swap)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun x s =>
      h.inner (_root_.Diffeomorph.compactSupportTrajectories v v.contMDiff hsupp x s)
        (v (_root_.Diffeomorph.compactSupportTrajectories v v.contMDiff hsupp x s))
        (v (_root_.Diffeomorph.compactSupportTrajectories v v.contMDiff hsupp x s))) hj
    (continuous_const (y := L))

/-- Actual flow length depends continuously on its initial point. -/
theorem continuous_compactSupportTrajectory_length
    (h : SmoothRiemannianMetric I M)
    (v : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hsupp : IsCompact (tsupport (v : (x : M) → TangentSpace I x))) (L : ℝ) :
    Continuous (fun x => ∫ s in (0 : ℝ)..L,
      Real.sqrt (h.inner (_root_.Diffeomorph.compactSupportTrajectories v v.contMDiff hsupp x s)
        (v (_root_.Diffeomorph.compactSupportTrajectories v v.contMDiff hsupp x s))
        (v (_root_.Diffeomorph.compactSupportTrajectories v v.contMDiff hsupp x s)))) := by
  have hj := (DifferentialGeometry.Geometry.Metric.contMDiff_metric_inner h v v).continuous.comp
    ((_root_.Diffeomorph.contMDiff_compactSupportFlow v v.contMDiff hsupp).continuous.comp
      continuous_swap)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun x s => Real.sqrt
      (h.inner (_root_.Diffeomorph.compactSupportTrajectories v v.contMDiff hsupp x s)
        (v (_root_.Diffeomorph.compactSupportTrajectories v v.contMDiff hsupp x s))
        (v (_root_.Diffeomorph.compactSupportTrajectories v v.contMDiff hsupp x s)))) hj.sqrt
    (continuous_const (y := L))
variable [MeasurableSpace M] [OpensMeasurableSpace M]
/-- Compact field support makes actual flow action integrable for every finite initial measure. -/
theorem integrable_compactSupportTrajectory_action
    (h : SmoothRiemannianMetric I M)
    (v : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hsupp : IsCompact (tsupport (v : (x : M) → TangentSpace I x)))
    (μ : Measure M) [IsFiniteMeasure μ] {L : ℝ} (hL : 0 ≤ L) :
    let γ := _root_.Diffeomorph.compactSupportTrajectories v v.contMDiff hsupp
    Integrable (fun x => ∫ s in (0 : ℝ)..L, h.inner (γ x s) (v (γ x s)) (v (γ x s))) μ := by
  dsimp only
  let γ := _root_.Diffeomorph.compactSupportTrajectories v v.contMDiff hsupp
  let q : M × ℝ → ℝ := fun p => h.inner (γ p.1 p.2) (v (γ p.1 p.2)) (v (γ p.1 p.2))
  have hj := (DifferentialGeometry.Geometry.Metric.contMDiff_metric_inner h v v).continuous.comp
    ((_root_.Diffeomorph.contMDiff_compactSupportFlow v v.contMDiff hsupp).continuous.comp
      continuous_swap)
  change Continuous q at hj
  obtain ⟨C, hC⟩ := exists_bound_metric_inner_self h v hsupp
  have hi : Integrable q (μ.prod (volume.restrict (Set.Ioc 0 L))) :=
    (integrable_const C).mono' hj.measurable.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun p => hC (γ p.1 p.2)))
  convert hi.integral_prod_left using 1
  funext x
  rw [intervalIntegral.integral_of_le hL]

/-- Actual flow length is square-integrable for every finite initial measure. -/
theorem memLp_two_compactSupportTrajectory_length
    (h : SmoothRiemannianMetric I M)
    (v : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hsupp : IsCompact (tsupport (v : (x : M) → TangentSpace I x)))
    (μ : Measure M) [IsFiniteMeasure μ] {L : ℝ} (hL : 0 ≤ L) :
    let γ := _root_.Diffeomorph.compactSupportTrajectories v v.contMDiff hsupp
    MemLp (fun x => ∫ s in (0 : ℝ)..L,
      Real.sqrt (h.inner (γ x s) (v (γ x s)) (v (γ x s)))) 2 μ := by
  dsimp only
  have hm := (continuous_compactSupportTrajectory_length h v hsupp L).measurable
    |>.aestronglyMeasurable (μ := μ)
  rw [memLp_two_iff_integrable_sq hm]
  apply ((integrable_compactSupportTrajectory_action h v hsupp μ hL).const_mul L).mono'
    (hm.pow 2)
  apply Filter.Eventually.of_forall
  intro x
  simpa only [Real.norm_eq_abs, Pi.pow_apply, abs_pow, sq_abs] using
    compactSupportTrajectories_length_sq_le_action h v hsupp hL x
end DifferentialGeometry.Geometry.Riemannian

