/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.Nash.Closed.Truncation
import RicciFlow.Analysis.Sobolev.Truncation.IntegerEnergy
import RicciFlow.Analysis.Sobolev.Truncation.Distribution
import RicciFlow.Analysis.Sobolev.Truncation.Recurrence
import RicciFlow.Analysis.Sequences.ShiftedPowerRecurrence

/-! # Strong Sobolev inequality from actual local diagonal heat control -/
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.HeatEquation
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Analysis.Sobolev
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem nonneg_strong_of_diagonal (g : SmoothRiemannianMetric I M)
    {f : M → ℝ}
    (hf : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target (f ∘ (extChartAt I α).symm))
    (hf0 : ∀ x, 0 ≤ f x) {C p T : ℝ} (hC : 0 ≤ C) (hp : 1 < p) (hT : 0 < T)
    (hdiag : ∀ t : ℝ, 0 < t → t ≤ T → ∀ x ∈ Function.support f,
      heatKernel g t x x ≤ C * t ^ (-p)) :
    (∫ x, f x ^ (2 * p / (p - 1)) ∂riemannianVolumeMeasure I M g) ^ (1 - p⁻¹) ≤
      16 * 2 ^ ((2 * p / (p - 1)) * (1 + p⁻¹)) * (2 ^ (p + 1) * C) ^ p⁻¹ *
        ((∫ x, normGradSqFun g f x ∂riemannianVolumeMeasure I M g) +
          (∫ x, f x ^ 2 ∂riemannianVolumeMeasure I M g) / (3 * T)) := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let q := 2 * p / (p - 1)
  let K := 2 ^ (q * (1 + p⁻¹)) * (2 ^ (p + 1) * C) ^ p⁻¹
  let b : ℤ → ℝ := fun k => (2 ^ q) ^ k * μ.real {x | (2 : ℝ) ^ k < f x}
  let e : ℤ → ℝ := fun k =>
    (∫ x, normGradSqFun g
      (fun y => levelTruncation ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) (f y)) x ∂μ) +
    (∫ x, levelTruncation ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) (f x) ^ 2 ∂μ) / T
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq : 0 < q := div_pos (mul_pos (by norm_num) hp0) hp1
  have hθ : p⁻¹ < 1 := (inv_lt_one₀ hp0).2 hp
  have hscale : q - 2 = q * p⁻¹ := by
    dsimp [q]
    field_simp
    ring
  have hcomp : HasCompactSupport f := HasCompactSupport.of_compactSpace f
  have hcont := continuous_of_chart_locallyLipschitz hf
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  have hbound : ∃ B : ℝ, ∀ x, f x ≤ B :=
    ⟨B, fun x => (le_abs_self _).trans (hB x (mem_univ x))⟩
  have hb (k : ℤ) : 0 ≤ b k := mul_nonneg (zpow_pos (by positivity) k).le measureReal_nonneg
  have he (k : ℤ) : 0 ≤ e k := add_nonneg
    (integral_nonneg (normGradSqFun_nonneg g _))
    (div_nonneg (integral_nonneg fun _ => sq_nonneg _) hT.le)
  have hK : 0 ≤ K := mul_nonneg (Real.rpow_nonneg (by norm_num) _)
    (Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hC) _)
  have hbs : Summable b := summable_dyadic_superlevel_volume μ hq (measure_ne_top μ _) hbound
  have hes := summable_integer_dyadic_energy_mass g hf hcomp hT
  have hrec (k : ℤ) : b (k + 1) ≤ K * b (k - 1) ^ p⁻¹ * e k := by
    have hs : 0 < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
    have hprev : (2 : ℝ) ^ (k - 1) = 2 ^ k / 2 := by
      rw [zpow_sub₀ (by norm_num), zpow_one]
    have hnext : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by
      rw [zpow_add₀ (by norm_num), zpow_one, mul_comm]
    have hab : (2 : ℝ) ^ k ≤ 2 ^ (k + 1) := by rw [hnext]; linarith
    have hraw := closed_buffered_truncation_energy g hf
      (c := (2 : ℝ) ^ (k - 1)) (a := (2 : ℝ) ^ k) (b := (2 : ℝ) ^ (k + 1))
      (zpow_pos (by norm_num) _).le (by rw [hprev]; linarith) hab hC hp0 hT hdiag
    rw [← (integral_energy_levelTruncation g hf hcomp hab).2] at hraw
    have hwidth : (2 : ℝ) ^ (k + 1) - 2 ^ k = 2 ^ k := by rw [hnext]; ring
    rw [hwidth] at hraw
    have hw := weighted_dyadic_recurrence hs
      (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hC) measureReal_nonneg hscale hraw
    have hplus : ((2 : ℝ) ^ q) ^ (k + 1) = (2 * 2 ^ k) ^ q := by
      rw [Real.rpow_zpow_comm (by norm_num : (0 : ℝ) ≤ 2) q (k + 1), hnext]
    have hminus : ((2 : ℝ) ^ q) ^ (k - 1) = (2 ^ k / 2) ^ q := by
      rw [Real.rpow_zpow_comm (by norm_num : (0 : ℝ) ≤ 2) q (k - 1), hprev]
    change (2 ^ q) ^ (k + 1) * μ.real {x | (2 : ℝ) ^ (k + 1) < f x} ≤
      K * ((2 ^ q) ^ (k - 1) * μ.real {x | (2 : ℝ) ^ (k - 1) < f x}) ^ p⁻¹ * e k
    rw [hplus, hminus]
    exact hw
  have hsum := RicciFlow.Analysis.Sequences.tsum_power_le_of_shifted_recurrence
    hb he hK (inv_nonneg.mpr hp0.le) hθ hbs hes.1 hrec
  have hm := integral_rpow_le_dyadic_superlevel_sum μ hcont.measurable hf0 hq
    (measure_ne_top μ _) hbound
  have hmoment := Real.rpow_le_rpow
    (integral_nonneg fun x => Real.rpow_nonneg (hf0 x) _) hm.2 (sub_nonneg.mpr hθ.le)
  have hqd : q * (1 - p⁻¹) = 2 := by
    dsimp [q]
    field_simp
  have hfour : ((4 : ℝ) ^ q) ^ (1 - p⁻¹) = 16 := by
    rw [← Real.rpow_mul (by norm_num), hqd]
    norm_num
  rw [Real.mul_rpow (by positivity) (tsum_nonneg hb), hfour] at hmoment
  have hstrong := hmoment.trans (mul_le_mul_of_nonneg_left hsum (by norm_num))
  have hfinal := hstrong.trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hes.2 hK) (by norm_num))
  simpa only [K, q, mul_assoc] using hfinal

/-- Actual diagonal heat control on the support of a chart-locally-Lipschitz
signed test gives a strong Sobolev inequality with the same time horizon.
The geometric production of the diagonal bound is a separate hypothesis. -/
theorem closed_sobolev_of_local_diagonal_bound (g : SmoothRiemannianMetric I M)
    {f : M → ℝ}
    (hf : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target (f ∘ (extChartAt I α).symm))
    {C p T : ℝ} (hC : 0 ≤ C) (hp : 1 < p) (hT : 0 < T)
    (hdiag : ∀ t : ℝ, 0 < t → t ≤ T → ∀ x ∈ Function.support f,
      heatKernel g t x x ≤ C * t ^ (-p)) :
    (∫ x, |f x| ^ (2 * p / (p - 1)) ∂riemannianVolumeMeasure I M g) ^ (1 - p⁻¹) ≤
      16 * 2 ^ ((2 * p / (p - 1)) * (1 + p⁻¹)) * (2 ^ (p + 1) * C) ^ p⁻¹ *
        ((∫ x, normGradSqFun g f x ∂riemannianVolumeMeasure I M g) +
          (∫ x, f x ^ 2 ∂riemannianVolumeMeasure I M g) / (3 * T)) := by
  have haf (α : M) : LocallyLipschitzOn (extChartAt I α).target
      ((fun y => |f y|) ∘ (extChartAt I α).symm) :=
    RicciFlow.Analysis.Manifold.locallyLipschitzOn_abs (hf α)
  have has : Function.support (fun x => |f x|) = Function.support f := by
    ext x
    simp [Function.mem_support]
  have hb := nonneg_strong_of_diagonal g haf (fun x => abs_nonneg (f x)) hC hp hT
    (by simpa only [has] using hdiag)
  have he := integral_congr_ae (RicciFlow.Analysis.Manifold.ae_gradient_energy_abs_eq g hf)
  have he' : (∫ x, normGradSqFun g (fun y => |f y|) x ∂riemannianVolumeMeasure I M g) =
      ∫ x, normGradSqFun g f x ∂riemannianVolumeMeasure I M g := by
    change (∫ x, g.inner x (gradientFun g (fun y => |f y|) x)
      (gradientFun g (fun y => |f y|) x) ∂riemannianVolumeMeasure I M g) =
        ∫ x, g.inner x (gradientFun g f x) (gradientFun g f x)
          ∂riemannianVolumeMeasure I M g
    exact he
  simpa only [he', sq_abs] using hb

end RicciFlow.Analysis.Sobolev
