/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import DifferentialGeometry.Analysis.ODE.Flow.Complete
import DifferentialGeometry.Geometry.Metric.CurveSpeed
import Mathlib.Tactic

/-! Intrinsic displacement of the canonical complete flow of a bounded vector field. -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Analysis.ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- A globally bounded smooth complete field has the expected intrinsic
displacement bound along its actual canonical trajectories, at all real times. -/
theorem riemannianEDistOf_curveAt_le
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hc : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ X)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x, Real.sqrt (g.inner x (X x) (X x)) ≤ C)
    (x : M) (s t : ℝ) :
    riemannianEDistOf g (curveAt X hc x s) (curveAt X hc x t) ≤
      ENNReal.ofReal (C * |t - s|) := by
  have hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 (curveAt X hc x) := by
    have hp : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I) ∞
        (fun r : ℝ => (r, x)) := contMDiff_id.prodMk contMDiff_const
    exact ((contMDiff_curveAt X X.contMDiff hc).comp hp).of_le (by simp)
  have hv (r : ℝ) : mfderiv 𝓘(ℝ, ℝ) I (curveAt X hc x) r 1 = X (curveAt X hc x r) := by
    rw [(curveAt_integralCurve X hc x r).mfderiv]
    change (1 : ℝ) • X (curveAt X hc x r) = _
    exact one_smul ℝ _
  have hordered (a b : ℝ) (hab : a ≤ b) :
      riemannianEDistOf g (curveAt X hc x a) (curveAt X hc x b) ≤
        ENNReal.ofReal (C * (b - a)) := by
    have hh := Geometry.riemannianEDistOf_le_of_curve_speed_bound g hab hγ.contMDiffOn
      (fun r _ => by rw [hv r]; exact hbound _)
    simpa only [ENNReal.ofReal_mul hC] using hh
  rcases le_total s t with hst | hts
  · simpa only [abs_of_nonneg (sub_nonneg.mpr hst)] using hordered s t hst
  · rw [riemannianEDistOf_comm, abs_of_nonpos (sub_nonpos.mpr hts), neg_sub]
    exact hordered t s hts
end DifferentialGeometry.Analysis.ODE
