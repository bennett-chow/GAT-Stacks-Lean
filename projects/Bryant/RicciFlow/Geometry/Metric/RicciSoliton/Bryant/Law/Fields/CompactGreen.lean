/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.WeightedCoercivity

/-! # Weighted Green identities with compact support in the testing slot

The barrier and soliton potential need no support restriction. The compact
test multiplier makes the weighted gradient flux compactly supported.
-/

noncomputable section
open Bundle Filter Set Manifold MeasureTheory
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace BryantBlueprint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
local notation "Vec" => Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯

/-- The weighted Green identity with a noncompact second factor and a compactly
supported first factor. Written as one integral so it also supplies a divergence formula. -/
theorem weighted_green_compact_test (g : SmoothRiemannianMetric I M)
    (p u v : C^∞⟮I, M; ℝ⟯) (hu : HasCompactSupport u) :
    ∫ x, Real.exp (-p x) * (u x * weightedLaplacian g p v x +
      g.inner x (gradFun g u x) (gradFun g v x)) ∂(riemannianVolumeMeasure I M g) = 0 := by
  let e := fun x => Real.exp (-p x)
  have he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e := Real.contDiff_exp.contMDiff.comp p.contMDiff.neg
  let w := e * (u : M → ℝ)
  let X : Vec := gradG g v
  let Y := smoothSmul (I := I) w (he.mul u.contMDiff) X
  have hY : HasCompactSupport Y :=
    HasCompactSupport.of_support_subset_isCompact hu fun x hx => by
      by_contra hn
      apply hx
      change (e x * u x) • X x = 0
      rw [image_eq_zero_of_notMem_tsupport hn, mul_zero, zero_smul]
  rw [← integral_divergence_eq_zero_of_hasCompactSupport g Y hY]
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  have hde : tangentSectionAction X e x = -e x * tangentSectionAction X p x := by
    exact congrArg (fun L : TangentSpace I x →ₗ[ℝ] ℝ => L (X x))
      (mfderiv_exp_neg_toLinearMap ((p.contMDiff x).mdifferentiableAt (by simp)))
  rw [show Y = smoothSmul (I := I) w (he.mul u.contMDiff) X from rfl, divergence_g_smoothSmul]
  change e x * (u x * weightedLaplacian g p v x + _) =
    w x * divergenceG g X x + tangentSectionAction X (e * (u : M → ℝ)) x
  rw [tangentSectionAction_mul X he u.contMDiff, hde, tangentSectionAction_eq_inner_grad_g g p,
    tangentSectionAction_eq_inner_grad_g g u, weightedLaplacian_apply]
  change e x * (u x * (ΔG g v x - _) + _) = (e x * u x) * ΔG g v x +
    (-e x * g.inner x (gradFun g v x) (gradFun g p x) * u x +
      e x * g.inner x (gradFun g v x) (gradFun g u x))
  rw [g.symm x (gradFun g v x) (gradFun g p x), g.symm x (gradFun g v x) (gradFun g u x)]
  ring

end BryantBlueprint
