/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.CompactSupportTrajectories
import DifferentialGeometry.Geometry.Metric.CurveEnergy

/-!
# Actual flow length and Riemannian action

The actual integral-curve equation identifies the tangent derivative with
the vector field. Smooth compact-support flow trajectories therefore satisfy
the intrinsic distance/length and length/action inequalities, with finite
endpoint distance, for any smooth measuring metric. No metric completeness
or global comparison with a second metric is assumed.
-/

noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
/-- Actual flow energy is the integral of the metric pairing of the vector field. -/
theorem curveEnergy_eq_integral_of_isMIntegralCurve
    (h : SmoothRiemannianMetric I M) {v : (x : M) → TangentSpace I x}
    {γ : ℝ → M} (hγ : IsMIntegralCurve γ v) (a b : ℝ) :
    curveEnergy h γ a b = ∫ s in a..b, h.inner (γ s) (v (γ s)) (v (γ s)) := by
  unfold curveEnergy
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [(hγ s).mfderiv]
  change h.inner (γ s) ((1 : ℝ) • v (γ s)) ((1 : ℝ) • v (γ s)) = _
  rw [one_smul]
/-- Actual flow length is the integral of the speed of its vector field. -/
theorem arcLength_eq_integral_of_isMIntegralCurve
    (h : SmoothRiemannianMetric I M) {v : (x : M) → TangentSpace I x}
    {γ : ℝ → M} (hγ : IsMIntegralCurve γ v) (a b : ℝ) :
    Variation.arcLength h γ a b =
      ∫ s in a..b, Real.sqrt (h.inner (γ s) (v (γ s)) (v (γ s))) := by
  unfold Variation.arcLength
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [(hγ s).mfderiv]
  change Real.sqrt (h.inner (γ s) ((1 : ℝ) • v (γ s)) ((1 : ℝ) • v (γ s))) = _
  rw [one_smul]
variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
/-- The square of actual flow length is bounded by time times actual action. -/
theorem compactSupportTrajectories_length_sq_le_action
    (h : SmoothRiemannianMetric I M)
    (v : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hsupp : IsCompact (tsupport (v : (x : M) → TangentSpace I x)))
    {L : ℝ} (hL : 0 ≤ L) (x : M) :
    let γ := _root_.Diffeomorph.compactSupportTrajectories v v.contMDiff hsupp x
    (∫ s in (0 : ℝ)..L, Real.sqrt (h.inner (γ s) (v (γ s)) (v (γ s)))) ^ 2 ≤
      L * ∫ s in (0 : ℝ)..L, h.inner (γ s) (v (γ s)) (v (γ s)) := by
  dsimp only
  have hc := (_root_.Diffeomorph.contMDiff_compactSupportTrajectories v v.contMDiff hsupp x).of_le
    (show (1 : ℕ∞ω) ≤ ∞ from by simp)
  have ho := _root_.Diffeomorph.isMIntegralCurve_compactSupportTrajectories v v.contMDiff hsupp x
  have he := integrableOn_inner_mfderiv_self_of_contMDiffOn h (a := 0) (b := L) hc.contMDiffOn
  have hb := arcLength_sq_le_curveEnergy h hL he
  rw [arcLength_eq_integral_of_isMIntegralCurve h ho,
    curveEnergy_eq_integral_of_isMIntegralCurve h ho, sub_zero] at hb
  exact hb

/-- The intrinsic Riemannian endpoint distance is bounded by actual flow length. -/
theorem compactSupportTrajectories_distance_le_length
    (h : SmoothRiemannianMetric I M)
    (v : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hsupp : IsCompact (tsupport (v : (x : M) → TangentSpace I x)))
    {L : ℝ} (hL : 0 ≤ L) (x : M) :
    let γ := _root_.Diffeomorph.compactSupportTrajectories v v.contMDiff hsupp x
    (riemannianEDistOf h x (γ L)).toReal ≤
      ∫ s in (0 : ℝ)..L, Real.sqrt (h.inner (γ s) (v (γ s)) (v (γ s))) := by
  dsimp only
  have hc := (_root_.Diffeomorph.contMDiff_compactSupportTrajectories v v.contMDiff hsupp x).of_le
    (show (1 : ℕ∞ω) ≤ ∞ from by simp)
  have ho := _root_.Diffeomorph.isMIntegralCurve_compactSupportTrajectories v v.contMDiff hsupp x
  have hb := riemannianEDistOf_toReal_le_arcLength h hL hc.contMDiffOn
  rw [arcLength_eq_integral_of_isMIntegralCurve h ho,
    _root_.Diffeomorph.compactSupportTrajectories_initial] at hb
  exact hb

/-- Endpoints of one finite flow trajectory have finite intrinsic distance. -/
theorem compactSupportTrajectories_edist_ne_top
    (h : SmoothRiemannianMetric I M)
    (v : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hsupp : IsCompact (tsupport (v : (x : M) → TangentSpace I x)))
    {L : ℝ} (hL : 0 ≤ L) (x : M) :
    riemannianEDistOf h x (_root_.Diffeomorph.compactSupportTrajectories v v.contMDiff hsupp x L)
      ≠ ⊤ := by
  have hc := (_root_.Diffeomorph.contMDiff_compactSupportTrajectories v v.contMDiff hsupp x).of_le
    (show (1 : ℕ∞ω) ≤ ∞ from by simp)
  have hb := riemannianEDistOf_ne_top_of_mem_Icc h hc.contMDiffOn
    (show (0 : ℝ) ∈ Set.Icc 0 L from ⟨le_rfl, hL⟩)
    (show L ∈ Set.Icc 0 L from ⟨hL, le_rfl⟩)
  simpa only [_root_.Diffeomorph.compactSupportTrajectories_initial] using hb
end DifferentialGeometry.Geometry.Riemannian

