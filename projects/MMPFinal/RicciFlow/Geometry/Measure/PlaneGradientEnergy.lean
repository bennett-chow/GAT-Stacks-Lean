/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.PlaneGradient
import DifferentialGeometry.Geometry.Metric.Evaluation
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Integrability of the full plane-profile gradient

Bounded plane partials and the two actual coordinate gradient energies
produce the full profile-gradient domain and integral bound. The smooth
gradient section is used on a boundaryless manifold; no finite-volume
or bounded-coordinate hypothesis is imposed.
-/

noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
/-- Coordinate energies produce the full plane-profile gradient domain and its energy bound. -/
theorem integrable_planeProfile_gradient_energy
    (g : SmoothRiemannianMetric I M) (μ : Measure M)
    (X Y : C^∞⟮I, M; ℝ⟯) {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    {Cx Cy : ℝ}
    (hFx : ∀ x, |deriv (fun u => F (u, Y x)) (X x)| ≤ Cx)
    (hFy : ∀ x, |deriv (fun u => F (X x, u)) (Y x)| ≤ Cy)
    (hXe : Integrable (fun x => g.inner x (gradientFun g X x) (gradientFun g X x)) μ)
    (hYe : Integrable (fun x => g.inner x (gradientFun g Y x) (gradientFun g Y x)) μ) :
    Integrable (fun x => g.inner x (gradientFun g (fun y => F (X y, Y y)) x)
      (gradientFun g (fun y => F (X y, Y y)) x)) μ ∧
      (∫ x, g.inner x (gradientFun g (fun y => F (X y, Y y)) x)
        (gradientFun g (fun y => F (X y, Y y)) x) ∂μ) ≤
        2 * (Cx ^ 2 * (∫ x, g.inner x (gradientFun g X x) (gradientFun g X x) ∂μ) +
          Cy ^ 2 * (∫ x, g.inner x (gradientFun g Y x) (gradientFun g Y x) ∂μ)) := by
  let w : C^∞⟮I, M; ℝ⟯ := ⟨fun y => F (X y, Y y),
    hF.contMDiff.comp (X.contMDiff.prodMk_space Y.contMDiff)⟩
  let R : M → ℝ := fun x => 2 *
    (Cx ^ 2 * g.inner x (gradientFun g X x) (gradientFun g X x) +
      Cy ^ 2 * g.inner x (gradientFun g Y x) (gradientFun g Y x))
  have hb (x : M) : g.inner x (gradientFun g w x) (gradientFun g w x) ≤ R x :=
    metric_energy_gradient_plane_comp_le g
      (X.contMDiff.mdifferentiable (by simp) x) (Y.contMDiff.mdifferentiable (by simp) x)
      (hF.differentiable (by simp) _) (hFx x) (hFy x)
  have h₁ := hXe.const_mul (Cx ^ 2)
  have h₂ := hYe.const_mul (Cy ^ 2)
  have hR : Integrable R μ := by
    convert (h₁.add h₂).const_mul 2 using 1
  have hg (x : M) : gradientFun g w x = gradG g w x := by
    rw [grad_g_apply]
    rfl
  have hs := (contMDiff_metric_inner g (gradG g w) (gradG g w)).continuous
  have hi : Integrable (fun x => g.inner x (gradientFun g w x) (gradientFun g w x)) μ := by
    apply hR.mono'
    · simpa only [hg] using hs.measurable.aestronglyMeasurable (μ := μ)
    · exact Filter.Eventually.of_forall fun x => by
        simpa only [Real.norm_eq_abs,
          abs_of_nonneg (metric_inner_self_nonneg g x (gradientFun g w x))] using hb x
  refine ⟨hi, (integral_mono hi hR hb).trans_eq ?_⟩
  dsimp only [R]
  rw [integral_const_mul, integral_add h₁ h₂, integral_const_mul, integral_const_mul]
end DifferentialGeometry.Geometry.Operator
