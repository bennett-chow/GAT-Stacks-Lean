/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.KernelPowerComparisonScaled
import RicciFlow.Bamler.Structure.WeightedComparisonCoefficient
import RicciFlow.Bamler.Structure.SharpWeightedComparisonCoefficient
import RicciFlow.MeasureTheory.Integral.PowerComparison

/-!
# Weighted conjugate-kernel comparison at arbitrary scale

The canonical potentials are expressed using the dimensionally normalized
kernel densities and time ratios. The common positive density factor cancels,
leaving exactly the continuous unit-scale comparison coefficient.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Bamler.Structure

private theorem abs_log_normalization_le (n : ℕ) (L : ℝ≥0) {t : ℝ}
    (ht : 1 ≤ t) (hL : t - 1 ≤ L) :
    |(n : ℝ) / 2 * Real.log (4 * Real.pi * t)| ≤
      (n : ℝ) / 2 * Real.log (4 * Real.pi * (1 + L)) := by
  have hp : 0 < 4 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hpt : 1 ≤ 4 * Real.pi * t := by
    have hh := mul_le_mul_of_nonneg_left ht hp.le
    nlinarith only [hh, Real.pi_gt_three]
  rw [abs_of_nonneg (mul_nonneg (by positivity) (Real.log_nonneg hpt))]
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ (n : ℝ) / 2)
  exact Real.log_le_log (mul_pos hp (zero_lt_one.trans_le ht))
    (mul_le_mul_of_nonneg_left (by linarith only [hL]) hp.le)

private theorem normalized_potential_eq (n : ℕ) {δ τ k : ℝ}
    (hδ : 0 < δ) (hτ : 0 < τ) (hk : 0 < k) :
    -Real.log k - (n : ℝ) / 2 * Real.log (4 * Real.pi * τ) =
      -Real.log (δ ^ ((n : ℝ) / 2) * k) -
        (n : ℝ) / 2 * Real.log (4 * Real.pi * (τ / δ)) := by
  rw [Real.log_mul (Real.rpow_pos_of_pos hδ _).ne' hk.ne', Real.log_rpow hδ,
    show 4 * Real.pi * (τ / δ) = (4 * Real.pi * τ) / δ by ring,
    Real.log_div (by positivity) hδ.ne']
  ring

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [ConnectedSpace M] in
/-- Normalize the actual kernel densities once, before passing to their measures. -/
private theorem weighted_comparison_of_normalized_power
    {α₀ α₁ : ℝ} (hα₁ : α₁ < 1) {l C0 : ℝ} (hC0 : 0 < C0)
    (hl : l * (1 - α₁) = 1 - α₀) (L0 L1 : ℝ≥0)
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J)
    {K : KernelFunction M} {a b s r t₀ t₁ : ℝ}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (has : a ≤ s) (hsr : s < r) (ht₀ : r ≤ t₀) (ht₁ : r ≤ t₁)
    (ht₀b : t₀ ≤ b) (ht₁b : t₁ ≤ b) (x₀ x₁ : M)
    (hL0 : t₀ - r ≤ L0 * (r - s)) (hL1 : t₁ - r ≤ L1 * (r - s))
    (hpow : ∀ y, (r - s) ^ ((Module.finrank ℝ E : ℝ) / 2) * K x₁ t₁ y s ≤
      C0 * ((r - s) ^ ((Module.finrank ℝ E : ℝ) / 2) * K x₀ t₀ y s) ^ l) :
    let C := C0 ^ (1 - α₁) *
      Real.exp (|α₀| * ((Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * (1 + L0))) +
        |α₁| * ((Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * (1 + L1))))
    (∀ y, Real.exp (α₁ * kernelPotential S.family.metric K s t₁ x₁ y) * K x₁ t₁ y s ≤
      C * (Real.exp (α₀ * kernelPotential S.family.metric K s t₀ x₀ y) * K x₀ t₀ y s)) ∧
    (conjugateKernelMeasure S.family.metric K t₁ x₁ s).withDensity
        (fun y ↦ ENNReal.ofReal (Real.exp (α₁ * kernelPotential S.family.metric K s t₁ x₁ y))) ≤
      ENNReal.ofReal C • (conjugateKernelMeasure S.family.metric K t₀ x₀ s).withDensity
        (fun y ↦ ENNReal.ofReal (Real.exp (α₀ * kernelPotential S.family.metric K s t₀ x₀ y))) := by
  dsimp only
  let n := Module.finrank ℝ E
  let B0 := (n : ℝ) / 2 * Real.log (4 * Real.pi * (1 + L0))
  let B1 := (n : ℝ) / 2 * Real.log (4 * Real.pi * (1 + L1))
  have hCp := Real.rpow_pos_of_pos hC0 (1 - α₁)
  have hΔ : 0 < r - s := sub_pos.mpr hsr
  have hst₀ : s < t₀ := hsr.trans_le ht₀
  have hst₁ : s < t₁ := hsr.trans_le ht₁
  let v := (r - s) ^ ((n : ℝ) / 2)
  have hv : 0 < v := Real.rpow_pos_of_pos hΔ _
  let b₀ := (n : ℝ) / 2 * Real.log (4 * Real.pi * ((t₀ - s) / (r - s)))
  let b₁ := (n : ℝ) / 2 * Real.log (4 * Real.pi * ((t₁ - s) / (r - s)))
  have hratio (t : ℝ) (ht : r ≤ t) (L : ℝ≥0) (hL : t - r ≤ L * (r - s)) :
      1 ≤ (t - s) / (r - s) ∧ (t - s) / (r - s) - 1 ≤ L := by
    constructor
    · exact (one_le_div hΔ).mpr (by linarith only [ht])
    · have hh : (t - s) / (r - s) ≤ L + 1 :=
        (div_le_iff₀ hΔ).mpr (by nlinarith only [hL])
      linarith only [hh]
  have hb₀ : |b₀| ≤ B0 := abs_log_normalization_le n L0
    (hratio t₀ ht₀ L0 hL0).1 (hratio t₀ ht₀ L0 hL0).2
  have hb₁ : |b₁| ≤ B1 := abs_log_normalization_le n L1
    (hratio t₁ ht₁ L1 hL1).1 (hratio t₁ ht₁ L1 hL1).2
  have hfac : α₀ * b₀ - α₁ * b₁ ≤ |α₀| * B0 + |α₁| * B1 := by
    have h0 : α₀ * b₀ ≤ |α₀| * B0 := calc
      _ ≤ |α₀ * b₀| := le_abs_self _
      _ = |α₀| * |b₀| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hb₀ (abs_nonneg _)
    have h1 : -(α₁ * b₁) ≤ |α₁| * B1 := calc
      _ ≤ |-(α₁ * b₁)| := le_abs_self _
      _ = |α₁| * |b₁| := by rw [abs_neg, abs_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hb₁ (abs_nonneg _)
    linarith only [h0, h1]
  have hdensity : ∀ y, Real.exp (α₁ * kernelPotential S.family.metric K s t₁ x₁ y) *
      K x₁ t₁ y s ≤ (C0 ^ (1 - α₁) * Real.exp (|α₀| * B0 + |α₁| * B1)) *
        (Real.exp (α₀ * kernelPotential S.family.metric K s t₀ x₀ y) * K x₀ t₀ y s) := by
    intro y
    have hk₀ := hK.positive s t₀ has hst₀ ht₀b x₀ y
    have hk₁ := hK.positive s t₁ has hst₁ ht₁b x₁ y
    have h := Real.exp_mul_neg_log_sub_mul_le_of_power_le (mul_pos hv hk₀) (mul_pos hv hk₁)
      hC0 hα₁.le hl (hpow y) b₀ b₁
    have hpot₀ : kernelPotential S.family.metric K s t₀ x₀ y =
        -Real.log (v * K x₀ t₀ y s) - b₀ := normalized_potential_eq n hΔ (sub_pos.mpr hst₀) hk₀
    have hpot₁ : kernelPotential S.family.metric K s t₁ x₁ y =
        -Real.log (v * K x₁ t₁ y s) - b₁ := normalized_potential_eq n hΔ (sub_pos.mpr hst₁) hk₁
    rw [← hpot₀, ← hpot₁] at h
    have hh := h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hfac) hCp.le)
      (mul_nonneg (Real.exp_pos _).le (mul_pos hv hk₀).le))
    change Real.exp (α₁ * kernelPotential S.family.metric K s t₁ x₁ y) * K x₁ t₁ y s ≤
      (C0 ^ (1 - α₁) * Real.exp (|α₀| * B0 + |α₁| * B1)) *
        (Real.exp (α₀ * kernelPotential S.family.metric K s t₀ x₀ y) * K x₀ t₀ y s)
    apply (mul_le_mul_iff_of_pos_left hv).mp
    convert hh using 1 <;> ring
  refine ⟨hdensity, ?_⟩
  rw [conjugateKernelMeasure_of_lt _ _ hst₁, conjugateKernelMeasure_of_lt _ _ hst₀]
  apply withDensity_exp_le_of_density_le (sliceVolume S.family.metric s)
    ((hK.smooth.contMDiff_spatial has hst₀ ht₀b).continuous.comp
      (continuous_const.prodMk continuous_id)).measurable
    ((hK.smooth.contMDiff_spatial has hst₁ ht₁b).continuous.comp
      (continuous_const.prodMk continuous_id)).measurable
    (kernelPotential_contMDiff hK has hst₀ ht₀b x₀).continuous.measurable
    (kernelPotential_contMDiff hK has hst₁ ht₁b x₁).continuous.measurable
    (fun y ↦ (hK.positive s t₀ has hst₀ ht₀b x₀ y).le)
    (fun y ↦ (hK.positive s t₁ has hst₁ ht₁b x₁ y).le)
    (mul_pos hCp (Real.exp_pos _)).le
  exact hdensity

/-- Actual weighted conjugate measures obey the same explicit continuous
comparison at every positive time scale. The exponents may both be negative,
and either pole may supply the common-reference entropy lower bound. -/
theorem weighted_kernel_measure_comparison_bound
    {α₀ α₁ : ℝ} (hα : α₁ < α₀) (hα₀ : α₀ < 1)
    (R Y : ℝ) (D L0 L1 : ℝ≥0)
    (hsmall : 32 * (((1 - α₀) / (1 - α₁)) / (1 - (1 - α₀) / (1 - α₁))) *
      (kernelProfileLipschitz (Module.finrank ℝ E) 1 R : ℝ) ^ 2 * L1 ≤ 1)
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {K : KernelFunction M} {a b s r t₀ t₁ : ℝ}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (has : a ≤ s) (hsr : s < r) (ht₀ : r ≤ t₀) (ht₁ : r ≤ t₁)
    (ht₀b : t₀ ≤ b) (ht₁b : t₁ ≤ b) (x₀ x₁ : M)
    (hR : ∀ y, R / (r - s) ≤ metricScalarAt (S.family.metric s) y)
    (hL0 : t₀ - r ≤ L0 * (r - s)) (hL1 : t₁ - r ≤ L1 * (r - s))
    (hW : (riemannianWassersteinOne (S.family.metric r)
      (conjugateKernelProbability S.family.metric K hK (has.trans hsr.le) ht₀ ht₀b x₀)
      (conjugateKernelProbability S.family.metric K hK (has.trans hsr.le) ht₁ ht₁b x₁)).toReal
        ≤ D * Real.sqrt (r - s))
    (hN : -Y ≤ pointedNashEntropy S.family.metric K s t₀ x₀ ∨
      -Y ≤ pointedNashEntropy S.family.metric K s t₁ x₁) :
    (conjugateKernelMeasure S.family.metric K t₁ x₁ s).withDensity
        (fun y ↦ ENNReal.ofReal (Real.exp (α₁ * kernelPotential S.family.metric K s t₁ x₁ y))) ≤
      ENNReal.ofReal (weightedKernelComparisonConstant (Module.finrank ℝ E)
        α₀ α₁ R Y D L0 L1) • (conjugateKernelMeasure S.family.metric K t₀ x₀ s).withDensity
        (fun y ↦ ENNReal.ofReal (Real.exp (α₀ * kernelPotential S.family.metric K s t₀ x₀ y))) := by
  let l := (1 - α₀) / (1 - α₁)
  have hp : 0 < 1 - α₁ := sub_pos.mpr (hα.trans hα₀)
  have hl0 : 0 < l := div_pos (sub_pos.mpr hα₀) hp
  have hl1 : l < 1 := (div_lt_one hp).mpr (by linarith only [hα])
  have hl : l * (1 - α₁) = 1 - α₀ := div_mul_cancel₀ _ hp.ne'
  exact (weighted_comparison_of_normalized_power (hα.trans hα₀)
    (kernelPowerComparisonOrConstant_pos _ _ _ _ _ _ _) hl L0 L1 S hK has hsr
    ht₀ ht₁ ht₀b ht₁b x₀ x₁ hL0 hL1
    (normalized_kernel_power_comparison_bound_of_entropy_or hl0 hl1 R Y D L0 L1 hsmall
      S hS hK hg hflow hcarrier has hsr ht₀ ht₁ ht₀b ht₁b x₀ x₁ hR hL0 hL1 hW hN)).2

/-- Sharp weighted domination retains the exact first-pole entropy factor. -/
theorem weighted_kernel_measure_comparison_sharp_bound
    {α₀ α₁ : ℝ} (hα : α₁ < α₀) (hα₀ : α₀ < 1)
    (R : ℝ) (D L0 L1 : ℝ≥0)
    (hsmall : 32 * (((1 - α₀) / (1 - α₁)) / (1 - (1 - α₀) / (1 - α₁))) *
      (kernelProfileLipschitz (Module.finrank ℝ E) 1 R : ℝ) ^ 2 * L1 ≤ 1)
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {K : KernelFunction M} {a b s r t₀ t₁ : ℝ}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (has : a ≤ s) (hsr : s < r) (ht₀ : r ≤ t₀) (ht₁ : r ≤ t₁)
    (ht₀b : t₀ ≤ b) (ht₁b : t₁ ≤ b) (x₀ x₁ : M)
    (hR : ∀ y, R / (r - s) ≤ metricScalarAt (S.family.metric s) y)
    (hL0 : t₀ - r ≤ L0 * (r - s)) (hL1 : t₁ - r ≤ L1 * (r - s))
    (hW : (riemannianWassersteinOne (S.family.metric r)
      (conjugateKernelProbability S.family.metric K hK (has.trans hsr.le) ht₀ ht₀b x₀)
      (conjugateKernelProbability S.family.metric K hK (has.trans hsr.le) ht₁ ht₁b x₁)).toReal
        ≤ D * Real.sqrt (r - s))
    :
    (conjugateKernelMeasure S.family.metric K t₁ x₁ s).withDensity
        (fun y ↦ ENNReal.ofReal (Real.exp (α₁ * kernelPotential S.family.metric K s t₁ x₁ y))) ≤
      ENNReal.ofReal (weightedKernelComparisonSharpConstant (Module.finrank ℝ E)
        α₀ α₁ R D L0 L1 *
          Real.exp (-(α₀ - α₁) * pointedNashEntropy S.family.metric K s t₀ x₀)) •
        (conjugateKernelMeasure S.family.metric K t₀ x₀ s).withDensity
        (fun y ↦ ENNReal.ofReal (Real.exp (α₀ * kernelPotential S.family.metric K s t₀ x₀ y)))
    := by
  let l := (1 - α₀) / (1 - α₁)
  have hp : 0 < 1 - α₁ := sub_pos.mpr (hα.trans hα₀)
  have hl0 : 0 < l := div_pos (sub_pos.mpr hα₀) hp
  have hl1 : l < 1 := (div_lt_one hp).mpr (by linarith only [hα])
  have hl : l * (1 - α₁) = 1 - α₀ := div_mul_cancel₀ _ hp.ne'
  let C0 := kernelPowerComparisonSharpConstant (Module.finrank ℝ E) l R D L0 L1
  let N0 := pointedNashEntropy S.family.metric K s t₀ x₀
  have hC0 : 0 < C0 := kernelPowerComparisonSharpConstant_pos _ _ _ _ _ _
  have hcomp := (weighted_comparison_of_normalized_power (hα.trans hα₀)
    (mul_pos hC0 (Real.exp_pos (-(1 - l) * N0))) hl L0 L1 S hK has hsr
    ht₀ ht₁ ht₀b ht₁b x₀ x₁ hL0 hL1
    (normalized_kernel_power_comparison_sharp_bound hl0 hl1 R D L0 L1 hsmall
      S hS hK hg hflow hcarrier has hsr ht₀ ht₁ ht₀b ht₁b x₀ x₁ hR hL0 hL1 hW)).2
  have he : (-(1 - l) * N0) * (1 - α₁) = -(α₀ - α₁) * N0 := by
    have hh : (1 - l) * (1 - α₁) = α₀ - α₁ := by nlinarith only [hl]
    nlinarith only [congrArg (fun x : ℝ ↦ x * N0) hh]
  rw [Real.mul_rpow hC0.le (Real.exp_pos _).le, ← Real.exp_mul, he] at hcomp
  convert hcomp using 1
  simp only [weightedKernelComparisonSharpConstant, C0, N0, l]
  congr 2
  ring

end RicciFlow.Bamler.Structure
