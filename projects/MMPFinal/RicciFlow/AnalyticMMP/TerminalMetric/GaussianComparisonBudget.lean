/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.AnalyticMMP.TerminalMetric.GaussianComparisonField
import RicciFlow.Geometry.Measure.PlaneDivergenceBudget
import DifferentialGeometry.Geometry.Metric.Evaluation
import RicciFlow.AnalyticMMP.TerminalMetric.GaussianComparisonBounds

/-!
# Energy and actual divergence error of the Gaussian comparison field

Bounded coefficients and directions give finite field energy. Six actual
coordinate and score errors give an L1 divergence-defect budget with
separate coefficient constants. No selected-clock convergence is assumed
or concluded by these fixed-source estimates.
-/

noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff
namespace AnalyticMMP.TerminalMetric
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
/-- Bounded actual Gaussian coefficients give finite comparison-field energy on a finite source. -/
theorem integrable_gaussianComparisonField_energy
    (g : SmoothRiemannianMetric I M)
    {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    {X Y : M → ℝ} (hX : ContMDiff I 𝓘(ℝ) ∞ X) (hY : ContMDiff I 𝓘(ℝ) ∞ Y)
    (B K : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (s : ℝ) (μ : Measure M) [IsFiniteMeasure μ]
    {C A : ℝ}
    (hp : ∀ x, |gaussianPlaneProfile (deriv a) b s (X x, Y x)| ≤ C)
    (hq : ∀ x, |gaussianPlaneProfile a (deriv b) s (X x, Y x)| ≤ C)
    (hB : ∀ x, g.inner x (B x) (B x) ≤ A ^ 2)
    (hK : ∀ x, g.inner x (K x) (K x) ≤ A ^ 2) :
    let V := gaussianComparisonField ha hb hX hY B K s
    Integrable (fun x => g.inner x (V x) (V x)) μ ∧
      (∫ x, g.inner x (V x) (V x) ∂μ) ≤ C ^ 2 * A ^ 2 * μ.real Set.univ := by
  let V := gaussianComparisonField ha hb hX hY B K s
  have hbound (x : M) : g.inner x (V x) (V x) ≤ C ^ 2 * A ^ 2 := by
    let p := gaussianPlaneProfile (deriv a) b s (X x, Y x)
    let q := gaussianPlaneProfile a (deriv b) s (X x, Y x)
    have hid : V x = ((1 / 2 : ℝ) * p) • B x + ((1 / 2 : ℝ) * q) • K x := by
      simp only [V, gaussianComparisonField_apply, smul_add, smul_smul, p, q]
    have h := metric_energy_two_field_le g ((1 / 2 : ℝ) * p)
      ((1 / 2 : ℝ) * q) A A B K hB hK x
    change g.inner x (((1 / 2 : ℝ) * p) • B x + ((1 / 2 : ℝ) * q) • K x)
      (((1 / 2 : ℝ) * p) • B x + ((1 / 2 : ℝ) * q) • K x) ≤ _ at h
    rw [hid]
    apply h.trans
    have hC : 0 ≤ C := (abs_nonneg p).trans (hp x)
    have hp2 : p ^ 2 ≤ C ^ 2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg p) hC).2 (hp x)
    have hq2 : q ^ 2 ≤ C ^ 2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg q) hC).2 (hq x)
    nlinarith only [mul_le_mul_of_nonneg_right hp2 (sq_nonneg A),
      mul_le_mul_of_nonneg_right hq2 (sq_nonneg A)]
  have hi : Integrable (fun x => g.inner x (V x) (V x)) μ := by
    apply (integrable_const (C ^ 2 * A ^ 2)).mono'
      (contMDiff_metric_inner g V V).continuous.measurable.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (metric_inner_self_nonneg g x (V x))]
        using hbound x
  refine ⟨hi, (integral_mono hi (integrable_const _) hbound).trans_eq ?_⟩
  simp only [integral_const, smul_eq_mul, mul_comm]
end AnalyticMMP.TerminalMetric

noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff
namespace AnalyticMMP.TerminalMetric
open DifferentialGeometry DifferentialGeometry.Geometry.Operator GaussianCalculus
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
/-- Six coordinate and score errors control the actual Gaussian comparison divergence defect. -/
theorem gaussianComparisonField_divergence_error_budget
    (g : SmoothRiemannianMetric I M) (m : M → ℝ)
    {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    {X Y : M → ℝ} (hX : ContMDiff I 𝓘(ℝ) ∞ X) (hY : ContMDiff I 𝓘(ℝ) ∞ Y)
    (B K : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (s : ℝ) (μ : Measure M) {CB CK : ℝ}
    (hcoefB : ∀ x,
      |deriv (fun u => gaussianPlaneProfile (deriv a) b s (u, Y x)) (X x)| ≤ CB ∧
      |deriv (fun u => gaussianPlaneProfile (deriv a) b s (X x, u)) (Y x)| ≤ CB ∧
      |gaussianPlaneProfile (deriv a) b s (X x, Y x)| ≤ CB)
    (hcoefK : ∀ x,
      |deriv (fun u => gaussianPlaneProfile a (deriv b) s (u, Y x)) (X x)| ≤ CK ∧
      |deriv (fun u => gaussianPlaneProfile a (deriv b) s (X x, u)) (Y x)| ≤ CK ∧
      |gaussianPlaneProfile a (deriv b) s (X x, Y x)| ≤ CK)
    (hBX : Integrable (fun x => mvfderiv I X x (B x) - 1) μ)
    (hBY : Integrable (fun x => mvfderiv I Y x (B x)) μ)
    (hBs : Integrable (fun x => weightedDivergence g m B x + X x / 2) μ)
    (hKX : Integrable (fun x => mvfderiv I X x (K x)) μ)
    (hKY : Integrable (fun x => mvfderiv I Y x (K x) - 1) μ)
    (hKs : Integrable (fun x => weightedDivergence g m K x + Y x / 2) μ) :
    let R := fun x =>
      weightedDivergence g m (gaussianComparisonField ha hb hX hY B K s) x -
        (1 / 2 : ℝ) * planeSecondSum (gaussianPlaneProfile a b s) (X x, Y x)
    Integrable R μ ∧ (∫ x, |R x| ∂μ) ≤ (1 / 2 : ℝ) *
      (CB * ((∫ x, |mvfderiv I X x (B x) - 1| ∂μ) +
        (∫ x, |mvfderiv I Y x (B x)| ∂μ) +
        ∫ x, |weightedDivergence g m B x + X x / 2| ∂μ) +
       CK * ((∫ x, |mvfderiv I X x (K x)| ∂μ) +
        (∫ x, |mvfderiv I Y x (K x) - 1| ∂μ) +
        ∫ x, |weightedDivergence g m K x + Y x / 2| ∂μ)) := by
  have hda := (contDiff_infty_iff_deriv.mp ha).2
  have hdb := (contDiff_infty_iff_deriv.mp hb).2
  have hF₁ : ContDiff ℝ ∞ (gaussianPlaneProfile (deriv a) b s) :=
    (contDiff_gaussianPlaneProfile hda hb).comp (contDiff_const.prodMk contDiff_id)
  have hF₂ : ContDiff ℝ ∞ (gaussianPlaneProfile a (deriv b) s) :=
    (contDiff_gaussianPlaneProfile ha hdb).comp (contDiff_const.prodMk contDiff_id)
  have h₁ := integrable_plane_divergence_error_and_integral_abs_le g m B hX hY hF₁ 1 0 μ
    hcoefB hBX (by simpa only [sub_zero] using hBY)
    (by simpa only [one_mul, zero_mul, add_zero] using hBs)
  have h₂ := integrable_plane_divergence_error_and_integral_abs_le g m K hX hY hF₂ 0 1 μ
    hcoefK (by simpa only [sub_zero] using hKX) hKY
    (by simpa only [one_mul, zero_mul, zero_add] using hKs)
  dsimp only at h₁ h₂
  simp only [one_mul, zero_mul, add_zero, sub_zero] at h₁
  simp only [one_mul, zero_mul, zero_add, sub_zero] at h₂
  have hx (x : M) :
      deriv (fun u => gaussianPlaneProfile (deriv a) b s (u, Y x)) (X x) -
        X x / 2 * gaussianPlaneProfile (deriv a) b s (X x, Y x) =
      gaussianPlaneProfile (deriv (deriv a)) b s (X x, Y x) :=
    driftDerivative_x_gaussianPlaneProfile (hda.differentiable (by simp)) s (X x) (Y x)
  have hy (x : M) :
      deriv (fun u => gaussianPlaneProfile a (deriv b) s (X x, u)) (Y x) -
        Y x / 2 * gaussianPlaneProfile a (deriv b) s (X x, Y x) =
      gaussianPlaneProfile a (deriv (deriv b)) s (X x, Y x) :=
    driftDerivative_y_gaussianPlaneProfile (hdb.differentiable (by simp)) s (X x) (Y x)
  simp_rw [hx] at h₁
  simp_rw [hy] at h₂
  let rB := fun x => weightedDivergence g m
      (fun y => gaussianPlaneProfile (deriv a) b s (X y, Y y) • B y) x -
      gaussianPlaneProfile (deriv (deriv a)) b s (X x, Y x)
  let rK := fun x => weightedDivergence g m
      (fun y => gaussianPlaneProfile a (deriv b) s (X y, Y y) • K y) x -
      gaussianPlaneProfile a (deriv (deriv b)) s (X x, Y x)
  have hsum : Integrable (fun x => rB x + rK x) μ := h₁.1.add h₂.1
  have haB : Integrable (fun x => |rB x|) μ := by
    simpa only [Real.norm_eq_abs] using h₁.1.norm
  have haK : Integrable (fun x => |rK x|) μ := by
    simpa only [Real.norm_eq_abs] using h₂.1.norm
  have htriangle : (∫ x, |rB x + rK x| ∂μ) ≤
      (∫ x, |rB x| ∂μ) + ∫ x, |rK x| ∂μ := by
    have ht := integral_mono (by simpa only [Real.norm_eq_abs] using hsum.norm)
      (haB.add haK) (fun x => abs_add_le (rB x) (rK x))
    simp only [Pi.add_apply] at ht
    rwa [integral_add haB haK] at ht
  dsimp only
  simp_rw [weightedDivergence_gaussianComparisonField_sub_secondSum g m ha hb hX hY B K s]
  refine ⟨hsum.const_mul (1 / 2), ?_⟩
  change (∫ x, |(1 / 2 : ℝ) * (rB x + rK x)| ∂μ) ≤ _
  simp_rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left htriangle (by norm_num : 0 ≤ (1 / 2 : ℝ))).trans
    (mul_le_mul_of_nonneg_left (add_le_add h₁.2 h₂.2) (by norm_num))
end AnalyticMMP.TerminalMetric

noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff
namespace AnalyticMMP.TerminalMetric
open DifferentialGeometry DifferentialGeometry.Geometry.Operator GaussianCalculus
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
/-- Compact profiles and the six L1 errors produce the actual comparison divergence domain. -/
theorem integrable_weightedDivergence_gaussianComparisonField
    (g : SmoothRiemannianMetric I M) (m : M → ℝ)
    {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hca : HasCompactSupport a) (hcb : HasCompactSupport b)
    {X Y : M → ℝ} (hX : ContMDiff I 𝓘(ℝ) ∞ X) (hY : ContMDiff I 𝓘(ℝ) ∞ Y)
    (B K : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (s : ℝ) (μ : Measure M) [IsFiniteMeasure μ] {CB CK : ℝ}
    (hcoefB : ∀ x,
      |deriv (fun u => gaussianPlaneProfile (deriv a) b s (u, Y x)) (X x)| ≤ CB ∧
      |deriv (fun u => gaussianPlaneProfile (deriv a) b s (X x, u)) (Y x)| ≤ CB ∧
      |gaussianPlaneProfile (deriv a) b s (X x, Y x)| ≤ CB)
    (hcoefK : ∀ x,
      |deriv (fun u => gaussianPlaneProfile a (deriv b) s (u, Y x)) (X x)| ≤ CK ∧
      |deriv (fun u => gaussianPlaneProfile a (deriv b) s (X x, u)) (Y x)| ≤ CK ∧
      |gaussianPlaneProfile a (deriv b) s (X x, Y x)| ≤ CK)
    (hBX : Integrable (fun x => mvfderiv I X x (B x) - 1) μ)
    (hBY : Integrable (fun x => mvfderiv I Y x (B x)) μ)
    (hBs : Integrable (fun x => weightedDivergence g m B x + X x / 2) μ)
    (hKX : Integrable (fun x => mvfderiv I X x (K x)) μ)
    (hKY : Integrable (fun x => mvfderiv I Y x (K x) - 1) μ)
    (hKs : Integrable (fun x => weightedDivergence g m K x + Y x / 2) μ) :
    Integrable (weightedDivergence g m (gaussianComparisonField ha hb hX hY B K s)) μ := by
  have hR := (gaussianComparisonField_divergence_error_budget
    g m ha hb hX hY B K s μ hcoefB hcoefK hBX hBY hBs hKX hKY hKs).1
  have hG := integrable_planeSecondSum_gaussianPlaneProfile_comp (μ := μ)
    ha hb hca hcb (hX.continuous.measurable.prodMk hY.continuous.measurable) s
  exact (hR.add (hG.const_mul (1 / 2))).congr
    (Filter.Eventually.of_forall fun x => sub_add_cancel _ _)
end AnalyticMMP.TerminalMetric
