/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.Cutoff.SublevelRamp
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.IntegrationByParts
import DifferentialGeometry.Geometry.Operator.Laplacian.Basic
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # Green identities with compact sublevel tests

Smooth scalar profiles supply actual compactly supported vector fields.
The one-sided ramp limit makes its boundary term vanish even at critical
heights; no regular-level or level-area identification is required.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold MeasureTheory
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Integral.DivergenceTheorem
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Global Green identity for a smooth scalar profile whose composition with
the potential has compact support. The vector field is constructed from the
actual gradient and profile. -/
theorem integral_profile_laplacian_add_deriv_normGradSq_eq_zero
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport (fun x => φ (f x))) :
    (∫ x, φ (f x) * ΔG g f x + deriv φ (f x) * normGradSqFun g f x
      ∂riemannianVolumeMeasure (I := I) (M := M) g) = 0 := by
  let u : M → ℝ := fun x => φ (f x)
  have hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u := hφ.comp_contMDiff f.contMDiff
  let X := smoothSmul (I := I) u hu (gradG g f)
  have hX : HasCompactSupport X := by
    apply HasCompactSupport.of_support_subset_isCompact hc
    intro x hx
    apply subset_tsupport
    intro hz
    apply hx
    change u x • gradFun g f x = 0
    change u x = 0 at hz
    rw [hz, zero_smul]
  have he (x : M) : divergenceG g X x =
      φ (f x) * ΔG g f x + deriv φ (f x) * normGradSqFun g f x := by
    rw [divergence_g_smoothSmul]
    congr 1
    rw [tangentSectionAction_def, grad_g_apply, ← inner_gradFun_right g u x (gradFun g f x)]
    have hg := gradFun_comp g (hφ.differentiable (by simp) (f x))
      (f.contMDiff.mdifferentiable (by simp) x)
    change g.inner x (gradFun g f x) (gradFun g (fun y => φ (f y)) x) = _
    rw [hg, map_smul, smul_eq_mul]
    rfl
  rw [← integral_congr_ae (Filter.Eventually.of_forall he)]
  exact integral_divergence_eq_zero_of_hasCompactSupport g X hX

open DifferentialGeometry.Analysis.CutoffProfile in
/-- A compact sublevel satisfies the ramp Green identity at every height.
The boundary factor vanishes, so no regular-value hypothesis is needed. -/
theorem integral_sublevel_deficit_laplacian_sub_normGradSq_eq_zero
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (s : ℝ)
    (hc : IsCompact {x : M | f x ≤ s}) :
    (∫ x in {x | f x < s}, (s - f x) * ΔG g f x - normGradSqFun g f x
      ∂riemannianVolumeMeasure (I := I) (M := M) g) = 0 := by
  classical
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let K := {x : M | f x ≤ s}
  let U := {x : M | f x < s}
  let L : M → ℝ := ΔG g f
  let N : M → ℝ := normGradSqFun g f
  let F : ℝ → M → ℝ := fun k x => sublevelRamp s k (f x) * L x +
    deriv (sublevelRamp s k) (f x) * N x
  let G : M → ℝ := U.indicator (fun x => (s - f x) * L x - N x)
  let B : M → ℝ := K.indicator (fun x =>
    |s - f x| * |L x| + (1 + derivBound) * |N x|)
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hLc : Continuous L := (Δ_g_contMDiff g f).continuous
  have hNc : Continuous N := (normGradSqFun_contMDiff g f.contMDiff).continuous
  have hBi : Integrable B μ := by
    apply IntegrableOn.integrable_indicator _ hc.measurableSet
    exact (((continuous_const.sub f.contMDiff.continuous).abs.mul hLc.abs).add
      (continuous_const.mul hNc.abs)).continuousOn.integrableOn_compact hc
  have hFm (k : ℝ) : AEStronglyMeasurable (F k) μ := by
    have hp := (contDiff_sublevelRamp s k).continuous.comp f.contMDiff.continuous
    have hd := ((contDiff_sublevelRamp s k).continuous_deriv (by simp)).comp
      f.contMDiff.continuous
    exact ((hp.mul hLc).add (hd.mul hNc)).aestronglyMeasurable
  have hbound (k : ℝ) (hk : 0 ≤ k) (x : M) : ‖F k x‖ ≤ B x := by
    by_cases hx : x ∈ K
    · rw [show B x = |s - f x| * |L x| + (1 + derivBound) * |N x| from
        Set.indicator_of_mem hx _]
      dsimp only [F]
      rw [Real.norm_eq_abs]
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_mul]
      apply add_le_add
      · apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        exact (abs_sublevelRamp_le hk (f x)).trans (by
          rw [max_eq_left (sub_nonneg.mpr hx), abs_of_nonneg (sub_nonneg.mpr hx)])
      · exact mul_le_mul_of_nonneg_right (abs_deriv_sublevelRamp_le s k (f x)) (abs_nonneg _)
    · have hsx : s ≤ f x := (lt_of_not_ge hx).le
      dsimp only [F]
      rw [sublevelRamp_eq_zero hk hsx, deriv_sublevelRamp_eq_zero hk hsx,
        zero_mul, zero_add, zero_mul, norm_zero,
        show B x = 0 from Set.indicator_of_notMem hx _]
  have hlimit (x : M) : Tendsto (fun k => F k x) atTop (𝓝 (G x)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_sublevelRamp_eq s (f x)] with k hk
    dsimp only [F]
    rw [hk.1, hk.2]
    by_cases hx : x ∈ U
    · rw [max_eq_left (sub_pos.mpr hx).le, ite_eq_left (show f x < s from hx),
        show G x = (s - f x) * L x - N x from Set.indicator_of_mem hx _]
      ring
    · rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt hx)), ite_eq_right (show ¬f x < s from hx),
        show G x = 0 from Set.indicator_of_notMem hx _]
      simp only [zero_mul, zero_add]
  have hzero (k : ℝ) (hk : 0 ≤ k) : (∫ x, F k x ∂μ) = 0 := by
    apply integral_profile_laplacian_add_deriv_normGradSq_eq_zero g f
      (contDiff_sublevelRamp s k)
    apply HasCompactSupport.of_support_subset_isCompact hc
    intro x hx
    by_contra hn
    exact hx (sublevelRamp_eq_zero hk (lt_of_not_ge hn).le)
  have ht := tendsto_integral_filter_of_dominated_convergence
    (l := atTop) (μ := μ) (F := F) (f := G) (bound := B)
    (Filter.Eventually.of_forall hFm)
    ((eventually_ge_atTop (0 : ℝ)).mono
      (fun k hk => Filter.Eventually.of_forall (hbound k hk)))
    hBi (Filter.Eventually.of_forall hlimit)
  have ht0 : Tendsto (fun k => ∫ x, F k x ∂μ) atTop (𝓝 (0 : ℝ)) := by
    apply tendsto_const_nhds.congr'
    exact (eventually_ge_atTop (0 : ℝ)).mono (fun k hk => (hzero k hk).symm)
  have he := tendsto_nhds_unique ht ht0
  simpa only [G,
    integral_indicator (isOpen_lt f.contMDiff.continuous continuous_const).measurableSet,
    U, L, N, μ] using he

end DifferentialGeometry.Integral.DivergenceTheorem
