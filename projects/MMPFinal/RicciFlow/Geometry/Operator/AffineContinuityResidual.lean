/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.WeightedDivergence
import RicciFlow.MeasureTheory.Measure.InitialFloorDensity

/-!
# Constant affine changes of the continuity density

For a time-independent field and constants epsilon,c, the residual of
(w+epsilon)/c is (residual(w)+epsilon*weightedDivergence(v))/c.
This follows from the actual time derivative and geometric product rule.
Fixed initial normalization therefore preserves global smoothness without
differentiating an integral in time. No sign assumption is needed for the identity.
-/

noncomputable section
open Bundle
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A constant affine density change has no time-normalization derivative. -/
theorem continuityResidual_add_div_const
    (g : SmoothRiemannianMetric I M) (m : M → ℝ)
    (v : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {w : ℝ → M → ℝ}
    (hw : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => w p.1 p.2))
    (ε c s : ℝ) (x : M) :
    continuityResidual g m v (fun t y => (w t y + ε) / c) s x =
      (continuityResidual g m v w s x + ε * weightedDivergence g m v x) / c := by
  have hws : ContMDiff I 𝓘(ℝ, ℝ) ∞ (w s) :=
    hw.comp (contMDiff_const.prodMk contMDiff_id)
  have hwx := hws.mdifferentiable (by simp) x
  have hρs := (hws.add (contMDiff_const (c := ε))).div_const c
  have hρx : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => (w s y + ε) / c) x :=
    hρs.mdifferentiable (by simp) x
  have hvx := v.contMDiff.mdifferentiable (by simp) x
  have hd : mvfderiv I (fun y => (w s y + ε) / c) x (v x) =
      mvfderiv I (w s) x (v x) / c := by
    have heq : (fun y => (w s y + ε) / c) = (fun y => c⁻¹ * (w s y + ε)) := by
      funext y
      ring
    have hsum : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => w s y + ε) x :=
      hwx.add (mdifferentiableAt_const (c := ε))
    rw [heq, DifferentialGeometry.mvfderiv_const_mul (I := I) c⁻¹ hsum]
    have ha : mvfderiv I (fun y => w s y + ε) x = mvfderiv I (w s) x := by
      change mvfderiv I (w s + (fun _ => ε)) x = _
      rw [mvfderiv_add hwx (mdifferentiableAt_const (c := ε)), mvfderiv_const, add_zero]
    rw [ha]
    simp only [smul_apply, smul_eq_mul]
    ring
  unfold continuityResidual
  rw [deriv_div_const, deriv_add_const,
    weightedDivergence_smul g m hρx hvx, weightedDivergence_smul g m hwx hvx, hd]
  ring

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Fixed initial normalization preserves joint smoothness for all real times. -/
theorem contMDiff_initiallyNormalizedFloorDensity
    [MeasurableSpace M] (μ : MeasureTheory.Measure M) {w : ℝ → M → ℝ}
    (hw : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => w p.1 p.2)) (ε : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => MeasureTheory.initiallyNormalizedFloorDensity μ w ε p.1 p.2) :=
  (hw.add contMDiff_const).div_const _
end DifferentialGeometry.Geometry.Operator

