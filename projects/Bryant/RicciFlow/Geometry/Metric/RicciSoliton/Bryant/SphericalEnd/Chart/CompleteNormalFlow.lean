/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.ODE.LinearGrowthComplete
import DifferentialGeometry.Bundle.FiberBundleHausdorff
import DifferentialGeometry.Geometry.Gradient.Normalized
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Completeness of the normal flow outside the critical region

For a smooth potential on a complete Riemannian manifold, its normalized gradient
can be modified where the squared gradient is less than one half to produce a
bounded complete smooth field. Thus the normalized gradient in Law's equation
(2.9) admits global flow coordinates as soon as trajectories stay in the region
where the gradient bound holds.
-/

noncomputable section
open Bundle Set Filter Manifold
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.ODE
namespace BryantBlueprint

private def speedDenominator (s : ℝ) := s + Real.smoothTransition (2 - 4 * s)

private theorem speedDenominator_smooth : ContDiff ℝ ∞ speedDenominator :=
  contDiff_id.add (Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul contDiff_id)))

private theorem speedDenominator_eq {s : ℝ} (hs : 1 / 2 ≤ s) : speedDenominator s = s := by
  simp [speedDenominator, Real.smoothTransition.zero_of_nonpos (by linarith : 2 - 4 * s ≤ 0)]

private theorem speedDenominator_lower {s : ℝ} (hs : 0 ≤ s) :
    1 / 4 ≤ speedDenominator s := by
  unfold speedDenominator
  by_cases h : s ≤ 1 / 4
  · rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 - 4 * s)]
    linarith
  · linarith [Real.smoothTransition.nonneg (2 - 4 * s)]

private theorem speedDenominator_bound {s : ℝ} (hs : 0 ≤ s) :
    s ≤ 16 * speedDenominator s ^ 2 := by
  by_cases h : 1 / 2 ≤ s
  · rw [speedDenominator_eq h]
    nlinarith [mul_nonneg hs (sub_nonneg.mpr h)]
  · have hd := speedDenominator_lower hs
    nlinarith [mul_nonneg (sub_nonneg.mpr hd)
      (show 0 ≤ speedDenominator s + 1 / 4 by linarith)]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M]

/-- A bounded complete smooth vector field agreeing with the potential-height
normal flow where the squared gradient is at least one half. -/
theorem exists_complete_normalizedGradient_extension
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    ∃ X : Cₛ^∞⟮I; E, TangentSpace I⟯,
      (∀ x, 1 / 2 ≤ normGradSqFun g f x → X x = Gradient.normalizedGradient g f x) ∧
      (∀ x, Real.sqrt (g.inner x (X x) (X x)) ≤ 4) ∧
      ∀ x, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ X := by
  let G := normGradSqFun g f
  have hG := normGradSqFun_contMDiff g hf
  let d (x : M) := speedDenominator (G x)
  have hpos (x : M) : 0 < d x :=
    (by norm_num : (0 : ℝ) < 1 / 4).trans_le (speedDenominator_lower (normGradSqFun_nonneg g f x))
  have hd : ContMDiff I 𝓘(ℝ) ∞ d := speedDenominator_smooth.contMDiff.comp hG
  let X : Cₛ^∞⟮I; E, TangentSpace I⟯ := ⟨fun x => (d x)⁻¹ • gradFun g f x,
    (hd.inv₀ fun x => (hpos x).ne').smul_section (WithBoundary.gradFun_contMDiff_total g hf)⟩
  have hspeed (x : M) : Real.sqrt (g.inner x (X x) (X x)) ≤ 4 := by
    apply (Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 4)).mpr
    change g.inner x ((d x)⁻¹ • gradFun g f x) ((d x)⁻¹ • gradFun g f x) ≤ _
    simp only [map_smul, smul_apply, smul_eq_mul]
    change (d x)⁻¹ * ((d x)⁻¹ * G x) ≤ _
    field_simp [hpos x]
    nlinarith only [speedDenominator_bound (normGradSqFun_nonneg g f x),
      show d x = speedDenominator (G x) from rfl]
  refine ⟨X, ?_, hspeed, ?_⟩
  · intro x hx
    change (speedDenominator (G x))⁻¹ • gradFun g f x = (G x)⁻¹ • gradFun g f x
    rw [speedDenominator_eq hx]
  · apply exists_globalIntegralCurve_of_linearGrowth g hg X X.contMDiff (Classical.arbitrary M)
      (show (0 : ℝ) ≤ 4 by norm_num)
    intro x
    apply (hspeed x).trans
    have hd₀ := (riemannianEDistOf (I := I) g (Classical.arbitrary M) x).toReal_nonneg
    linarith

end BryantBlueprint
