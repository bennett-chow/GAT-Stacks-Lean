/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.Rademacher
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus

/-! # Absolute value preserves actual scalar gradient energy almost everywhere -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold Topology
namespace RicciFlow.Analysis.Manifold

/-- Absolute value preserves local Lipschitz regularity on an arbitrary set. -/
theorem locallyLipschitzOn_abs {X : Type*} [PseudoEMetricSpace X]
    {S : Set X} {f : X → ℝ} (hf : LocallyLipschitzOn S f) :
    LocallyLipschitzOn S (fun x => |f x|) := by
  rw [locallyLipschitzOn_iff_restrict]
  have hnorm : LocallyLipschitz (fun t : ℝ => ‖t‖) := lipschitzWith_one_norm.locallyLipschitz
  have h := hnorm.comp hf.restrict
  change LocallyLipschitz (fun x : S => ‖f x‖) at h
  change LocallyLipschitz (fun x : S => |f x|)
  simpa only [Real.norm_eq_abs] using h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Wherever a scalar function and its absolute value are differentiable,
their actual metric-gradient energies agree, including at zero values. -/
theorem gradient_energy_abs_eq (g : SmoothRiemannianMetric I M) {f : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x)
    (ha : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => |f y|) x) :
    g.inner x (gradientFun g (fun y => |f y|) x) (gradientFun g (fun y => |f y|) x) =
      g.inner x (gradientFun g f x) (gradientFun g f x) := by
  rcases lt_trichotomy (f x) 0 with hneg | hz | hpos
  · have he : (fun y => |f y|) =ᶠ[𝓝 x] (-f) := by
      filter_upwards [hf.continuousAt.eventually (gt_mem_nhds hneg)] with y hy
      exact abs_of_neg hy
    have hg : gradientFun g (fun y => |f y|) x = gradientFun g (-f) x := by
      unfold gradientFun mvfderiv
      rw [he.mfderiv_eq]
      rfl
    rw [hg, gradientFun_neg g hf]
    simp only [map_neg, neg_apply, neg_neg]
  · have hmin : IsLocalMin (fun y => |f y|) x := by
      apply Eventually.of_forall
      intro y
      simpa only [hz, abs_zero] using abs_nonneg (f y)
    have hga := gradientFun_eq_zero_of_isLocalMin g hmin ha
    have hminSub : IsLocalMin (fun y => |f y| - f y) x := by
      apply Eventually.of_forall
      intro y
      simpa only [hz, abs_zero, sub_self] using sub_nonneg.mpr (le_abs_self (f y))
    have hgs := gradientFun_eq_zero_of_isLocalMin g hminSub (ha.sub hf)
    rw [gradientFun_sub g ha hf, hga, zero_sub, neg_eq_zero] at hgs
    rw [hga, hgs]
  · have he : (fun y => |f y|) =ᶠ[𝓝 x] f := by
      filter_upwards [hf.continuousAt.eventually (lt_mem_nhds hpos)] with y hy
      exact abs_of_pos hy
    have hg : gradientFun g (fun y => |f y|) x = gradientFun g f x := by
      unfold gradientFun mvfderiv
      rw [he.mfderiv_eq]
      rfl
    rw [hg]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Chartwise locally Lipschitz scalar functions have the same actual gradient
energy as their absolute value almost everywhere for actual metric volume. -/
theorem ae_gradient_energy_abs_eq [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target (f ∘ (extChartAt I α).symm)) :
    (fun x => g.inner x (gradientFun g (fun y => |f y|) x)
      (gradientFun g (fun y => |f y|) x)) =ᵐ[riemannianVolumeMeasure (I := I) (M := M) g]
      (fun x => g.inner x (gradientFun g f x) (gradientFun g f x)) := by
  have ha (α : M) : LocallyLipschitzOn (extChartAt I α).target
      ((fun y => |f y|) ∘ (extChartAt I α).symm) := locallyLipschitzOn_abs (hf α)
  filter_upwards [Integration.Measure.ae_mdifferentiableAt_of_chart_locallyLipschitz g hf,
    Integration.Measure.ae_mdifferentiableAt_of_chart_locallyLipschitz g ha] with x hx ha
  exact gradient_energy_abs_eq g hx ha

end RicciFlow.Analysis.Manifold
