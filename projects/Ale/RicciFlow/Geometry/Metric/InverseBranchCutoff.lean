/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted for new contributions by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.RadialCutoff
import DifferentialGeometry.Geometry.Metric.Basic
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! # Actual inverse-branch cutoff derivatives in metric coordinates

The lower pullback-metric inequality controls the actual inverse differential.
Composing with a metric-contracting tangent parametrization gives a bound in
that parametrization's norm. An orthonormal frame is the intended application.
-/

noncomputable section
open Bundle Set Function Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian
section Normed
variable {E F V H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A genuine local right inverse has differential norm at most two in any
metric-contracting tangent parametrization when the pullback metric is at
least one half of the Euclidean metric. No inverse-derivative bound is assumed. -/
theorem norm_mvfderiv_rightInverse_comp_le_two
    (g : SmoothRiemannianMetric I M) {f : E → M} {b : M → E}
    {q : M} (hright : (f ∘ b) =ᶠ[𝓝 q] id)
    (he : MDifferentiableAt 𝓘(ℝ, E) I f (b q))
    (hi : MDifferentiableAt I 𝓘(ℝ, E) b q)
    (hmetric : ∀ v : E, (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤
      g.inner (f (b q)) (mfderiv 𝓘(ℝ, E) I f (b q) v)
        (mfderiv 𝓘(ℝ, E) I f (b q) v))
    (L : V →L[ℝ] TangentSpace I q)
    (hL : ∀ v : V, g.inner q (L v) (L v) ≤ ‖v‖ ^ 2) :
    ‖(mvfderiv I b q).comp L‖ ≤ 2 := by
  have hq : f (b q) = q := (mem_of_mem_nhds hright :)
  have hD (v : TangentSpace I q) :
      mfderiv 𝓘(ℝ, E) I f (b q) (mfderiv I 𝓘(ℝ, E) b q v) =
        tangentSpaceCast I q (f (b q)) v := by
    rw [← mfderiv_comp_apply q he hi, hright.mfderiv_eq, mfderiv_id]
    rfl
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  have hm := hmetric (mvfderiv I b q (L v))
  change (1 / 2 : ℝ) * ‖mvfderiv I b q (L v)‖ ^ 2 ≤
    g.inner (f (b q))
      (mfderiv 𝓘(ℝ, E) I f (b q) (mfderiv I 𝓘(ℝ, E) b q (L v)))
      (mfderiv 𝓘(ℝ, E) I f (b q) (mfderiv I 𝓘(ℝ, E) b q (L v))) at hm
  rw [hD] at hm
  change (1 / 2 : ℝ) * ‖mvfderiv I b q (L v)‖ ^ 2 ≤
    g.inner (f (b q)) (show F from L v) (show F from L v) at hm
  rw [hq] at hm
  have hb := hm.trans (hL v)
  change ‖mvfderiv I b q (L v)‖ ≤ 2 * ‖v‖
  nlinarith [norm_nonneg (mvfderiv I b q (L v)), norm_nonneg v]

/-- A genuine inverse branch has differential norm at most two in any
metric-contracting tangent parametrization when the pullback metric is at
least one half of the Euclidean metric. No inverse-derivative bound is assumed. -/
theorem norm_mvfderiv_inverseBranch_comp_le_two
    (g : SmoothRiemannianMetric I M) (e : OpenPartialHomeomorph E M)
    {q : M} (hq : q ∈ e.target)
    (he : MDifferentiableAt 𝓘(ℝ, E) I e (e.symm q))
    (hi : MDifferentiableAt I 𝓘(ℝ, E) e.symm q)
    (hmetric : ∀ v : E, (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤
      g.inner (e (e.symm q)) (mfderiv 𝓘(ℝ, E) I e (e.symm q) v)
        (mfderiv 𝓘(ℝ, E) I e (e.symm q) v))
    (L : V →L[ℝ] TangentSpace I q)
    (hL : ∀ v : V, g.inner q (L v) (L v) ≤ ‖v‖ ^ 2) :
    ‖(mvfderiv I e.symm q).comp L‖ ≤ 2 := by
  apply norm_mvfderiv_rightInverse_comp_le_two g (f := e) (b := e.symm)
    (he := he) (hi := hi) (hmetric := hmetric) (L := L) (hL := hL)
  filter_upwards [e.open_target.mem_nhds hq] with z hz
  exact e.right_inv hz

end Normed

variable {E F V H M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual radial cutoff pulled through a genuine smooth local right inverse
has differential at most `2 C / rho` in metric-contracting tangent coordinates. -/
theorem norm_mvfderiv_radialSmoothCutoff_comp_rightInverse_le
    (g : SmoothRiemannianMetric I M) {f : E → M} {b : M → E}
    {q : M} (hright : (f ∘ b) =ᶠ[𝓝 q] id)
    (he : MDifferentiableAt 𝓘(ℝ, E) I f (b q))
    (hi : MDifferentiableAt I 𝓘(ℝ, E) b q)
    (hmetric : ∀ v : E, (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤
      g.inner (f (b q)) (mfderiv 𝓘(ℝ, E) I f (b q) v)
        (mfderiv 𝓘(ℝ, E) I f (b q) v))
    (L : V →L[ℝ] TangentSpace I q)
    (hL : ∀ v : V, g.inner q (L v) (L v) ≤ ‖v‖ ^ 2)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ‖(mvfderiv I (Real.radialSmoothCutoff ρ ∘ b) q).comp L‖ ≤
      2 * Real.radialSmoothCutoffDerivativeConstant / ρ := by
  have hd := (Real.contDiff_radialSmoothCutoff (E := E) ρ).differentiable (by simp)
  rw [mvfderiv_comp q (hd (b q)).mdifferentiableAt hi, mvfderiv_eq_fderiv]
  change ‖(fderiv ℝ (Real.radialSmoothCutoff ρ) (b q)).comp
    ((mvfderiv I b q).comp L)‖ ≤ _
  calc
    _ ≤ ‖fderiv ℝ (Real.radialSmoothCutoff ρ) (b q)‖ *
        ‖(mvfderiv I b q).comp L‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (Real.radialSmoothCutoffDerivativeConstant / ρ) * 2 := by
      apply mul_le_mul
        (Real.norm_fderiv_radialSmoothCutoff_le hρ (b q))
        (norm_mvfderiv_rightInverse_comp_le_two g hright he hi hmetric L hL)
        (norm_nonneg _)
      exact div_nonneg Real.radialSmoothCutoffDerivativeConstant_pos.le hρ.le
    _ = _ := by ring

/-- The actual radial cutoff pulled through a genuine smooth inverse branch
has differential at most `2 C / rho` in metric-contracting tangent coordinates. -/
theorem norm_mvfderiv_radialSmoothCutoff_inverseBranch_comp_le
    (g : SmoothRiemannianMetric I M) (e : OpenPartialHomeomorph E M)
    {q : M} (hq : q ∈ e.target)
    (he : MDifferentiableAt 𝓘(ℝ, E) I e (e.symm q))
    (hi : MDifferentiableAt I 𝓘(ℝ, E) e.symm q)
    (hmetric : ∀ v : E, (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤
      g.inner (e (e.symm q)) (mfderiv 𝓘(ℝ, E) I e (e.symm q) v)
        (mfderiv 𝓘(ℝ, E) I e (e.symm q) v))
    (L : V →L[ℝ] TangentSpace I q)
    (hL : ∀ v : V, g.inner q (L v) (L v) ≤ ‖v‖ ^ 2)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ‖(mvfderiv I (Real.radialSmoothCutoff ρ ∘ e.symm) q).comp L‖ ≤
      2 * Real.radialSmoothCutoffDerivativeConstant / ρ := by
  apply norm_mvfderiv_radialSmoothCutoff_comp_rightInverse_le g
    (f := e) (b := e.symm) (he := he) (hi := hi) (hmetric := hmetric)
    (L := L) (hL := hL) (hρ := hρ)
  filter_upwards [e.open_target.mem_nhds hq] with z hz
  exact e.right_inv hz

end DifferentialGeometry.Geometry.Riemannian
