/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Mass.SmoothCriterion
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Operations
import DifferentialGeometry.Geometry.Operator.NormGradSqScaling

/-! # Hamilton scaling and the additive normalization of the soliton potential -/

open Set Filter Manifold
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
noncomputable section
namespace BryantBlueprint
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

/-- Hamilton energy in the convention Ric = Hess f. -/
def hamiltonEnergy (g : SmoothRiemannianMetric I₄ M) (f : C^∞⟮I₄, M; ℝ⟯) (x : M) :=
  metricScalarAt g x + normGradSqFun g f x

/-- Neither the Hessian equation nor the additive shift changes the covariant Ricci tensor. -/
theorem steady_scale_shift (hsol : gradientRicciSoliton g (-f) 0) (a : ℝ) {C : ℝ}
    (hC : 0 < C) : gradientRicciSoliton (scaleMetric C hC g) (-(f - ContMDiffMap.const a)) 0 := by
  have h₁ := gradientRicciSoliton_add_const hsol a
  have h₂ := gradientRicciSoliton_scaleMetric h₁ C hC
  have he : -f + ContMDiffMap.const a = -(f - ContMDiffMap.const a) := by
    ext x
    change -(f x) + a = -(f x - a)
    ring
  simpa only [zero_div, he] using h₂

omit [T3Space M] in
/-- The inverse scale occurs in both terms of Hamilton's energy. -/
theorem hamiltonEnergy_scale_shift (a : ℝ) {C : ℝ} (hC : 0 < C) (x : M) :
    hamiltonEnergy (scaleMetric C hC g) (f - ContMDiffMap.const a) x =
      C⁻¹ * hamiltonEnergy g f x := by
  unfold hamiltonEnergy
  rw [metricScalarAt_scaleMetric, normGradSqFun_scaleMetric, mul_add]
  congr 2
  simp only [normGradSqFun_def]
  have he : gradFun g (fun y => f y - a) x = gradFun g f x := by
    rw [Connection.gradFun_sub g (f.contMDiff.mdifferentiable (by simp) x) mdifferentiableAt_const,
      Operator.gradFun_const, sub_zero]
  change g.inner x (gradFun g (fun y => f y - a) x) (gradFun g (fun y => f y - a) x) = _
  rw [he]

variable [ConnectedSpace M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
theorem constant_hamiltonEnergy (hsol : gradientRicciSoliton g (-f) 0) :
    ∃ C, ∀ x, hamiltonEnergy g f x = C := by
  obtain ⟨C, hC⟩ := gradientRicciSoliton_hamilton_constant hsol
  refine ⟨C, fun x => ?_⟩
  have h := hC x
  change metricScalarAt g x + g.inner x (gradFun g (fun y => -f y) x)
    (gradFun g (fun y => -f y) x) - 0 * _ = C at h
  simpa only [hamiltonEnergy, normGradSqFun_def, Connection.gradFun_neg g
    (f.contMDiff.mdifferentiable (by simp) x), map_neg, neg_apply, neg_neg, zero_mul, sub_zero]
    using h

/-- The normalization selects both the physical scale and an actual minimizer. The
coercivity hypothesis is the weak end consequence that the original potential tends to
positive infinity. -/
theorem exists_normalized_steady [NoncompactSpace M]
    (hcomp : RiemannianMetricComplete g) (hsol : gradientRicciSoliton g (-f) 0)
    (hsc : ∀ x, 0 < metricScalarAt g x) (hproper : Tendsto f (cocompact M) atTop) :
    ∃ (p : M) (C : ℝ) (hC : 0 < C), (∀ x, f p ≤ f x) ∧ (∀ x, hamiltonEnergy g f x = C) ∧
      NormalizedSmoothSoliton (scaleMetric C hC g) (f - ContMDiffMap.const (f p)) := by
  obtain ⟨p, hp⟩ := f.contMDiff.continuous.exists_forall_le hproper
  obtain ⟨C, hC⟩ := constant_hamiltonEnergy hsol
  have hpos : 0 < C := (hC p) ▸ add_pos_of_pos_of_nonneg (hsc p)
    (metric_inner_self_nonneg g p _)
  let F := f - ContMDiffMap.const (f p)
  refine ⟨p, C, hpos, hp, hC, inferInstance, inferInstance, hcomp.scaleMetric C hpos,
    steady_scale_shift hsol (f p) hpos, ?_, fun x => sub_nonneg.mpr (hp x), ⟨p, sub_self _⟩, ?_⟩
  · apply isProperMap_iff_tendsto_cocompact.mpr
    exact ⟨F.contMDiff.continuous,
      (tendsto_atTop_add_const_right _ (-f p) hproper).mono_right atTop_le_cocompact⟩
  · intro x
    refine ⟨?_, ?_⟩
    · rw [metricScalarAt_scaleMetric]
      exact mul_pos (inv_pos.mpr hpos) (hsc x)
    · change hamiltonEnergy (scaleMetric C hpos g) F x = 1
      rw [hamiltonEnergy_scale_shift, hC x, inv_mul_cancel₀ hpos.ne']

end BryantBlueprint
