/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Sobolev.RelaxedSlopeOrder
import RicciFlow.Analysis.Sobolev.RelaxedSlopeStability

/-!
# Restriction of actual relaxed slopes

The canonical L2 restriction map preserves actual relaxed slopes. The restricted
Cheeger energy is bounded by half the integral of the original canonical slope
squared over the restricted set, and hence by the original energy. Pointwise
minimality gives the canonical restriction inequality on proper spaces. This
module does not assert equality of canonical slopes under open restriction.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ENNReal NNReal BoundedContinuousFunction
namespace MeasureTheory.Lp
variable {X : Type*} [MeasurableSpace X]

def restrictL2 (μ : Measure X) (s : Set X) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 (μ.restrict s) :=
  LpToLpOfMeasureLeSMul (c := (1 : ℝ≥0∞)) (by simp)
    (by simpa only [one_smul] using Measure.restrict_le_self (μ := μ) (s := s))

theorem coeFn_restrictL2 (μ : Measure X) (s : Set X) (u : Lp ℝ 2 μ) :
    restrictL2 μ s u =ᵐ[μ.restrict s] u :=
  coeFn_LpToLpOfMeasureLeSMul _ _ u

theorem norm_restrictL2_le (μ : Measure X) (s : Set X) : ‖restrictL2 μ s‖ ≤ 1 := by
  simpa only [restrictL2, ENNReal.toReal_one, Real.one_rpow] using
    norm_LpToLpOfMeasureLeSMul_le (E := ℝ) (p := 2) (c := (1 : ℝ≥0∞))
      (by simp) (by simpa only [one_smul] using Measure.restrict_le_self (μ := μ) (s := s))

theorem restrictL2_toLp {μ : Measure X} (s : Set X) {f : X → ℝ} (hf : MemLp f 2 μ) :
    restrictL2 μ s (hf.toLp f) = (hf.restrict s).toLp f := by
  apply Lp.ext
  filter_upwards [coeFn_restrictL2 μ s (hf.toLp f),
    ae_restrict_of_ae hf.coeFn_toLp, (hf.restrict s).coeFn_toLp] with x hx hy hz
  exact hx.trans (hy.trans hz.symm)

theorem restrictL2_norm_sq (μ : Measure X) (s : Set X) (u : Lp ℝ 2 μ) :
    ‖restrictL2 μ s u‖ ^ 2 = ∫ x in s, u x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coeFn_restrictL2 μ s u] with x hx
  rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, hx]

end MeasureTheory.Lp

namespace MeasureTheory
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

theorem IsRelaxedSlope.restrict {μ : Measure X} {u G : Lp ℝ 2 μ}
    (hG : IsRelaxedSlope μ u G) (s : Set X) :
    IsRelaxedSlope (μ.restrict s) (Lp.restrictL2 μ s u) (Lp.restrictL2 μ s G) := by
  obtain ⟨f, K, hK, hf, H, hslope, hflim, hHlim⟩ := hG.exists_lipschitz_approximation
  have hu := ((Lp.restrictL2 μ s).continuous.tendsto u).comp hflim
  have hH := ((Lp.restrictL2 μ s).continuous.tendsto G).comp hHlim
  apply (isClosed_relaxedSlopePairs (μ.restrict s)).mem_of_tendsto (hu.prodMk_nhds hH)
  apply Eventually.of_forall
  intro n
  apply subset_closure
  refine ⟨f n, K n, hK n, (hf n).restrict s, (Lp.restrictL2_toLp s (hf n)).symm, ?_⟩
  filter_upwards [ae_restrict_of_ae (hslope n), Lp.coeFn_restrictL2 μ s (H n)] with x hx hy
  exact hx.trans_eq hy.symm

variable [OpensMeasurableSpace X]

theorem cheegerEnergy_restrict_le {μ : Measure X} (u : Lp ℝ 2 μ)
    (hu : cheegerEnergy μ u ≠ ∞) (s : Set X) :
    cheegerEnergy (μ.restrict s) (Lp.restrictL2 μ s u) ≤
      (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (∫ x in s, minimalRelaxedSlope u hu x ^ 2 ∂μ) := by
  have hh := ((minimalRelaxedSlope_spec u hu).1.restrict s).cheegerEnergy_le
  simpa only [Lp.restrictL2_norm_sq] using hh

theorem cheegerEnergy_restrict_ne_top {μ : Measure X} (u : Lp ℝ 2 μ)
    (hu : cheegerEnergy μ u ≠ ∞) (s : Set X) :
    cheegerEnergy (μ.restrict s) (Lp.restrictL2 μ s u) ≠ ∞ :=
  ((minimalRelaxedSlope_spec u hu).1.restrict s).cheegerEnergy_ne_top

theorem cheegerEnergy_restrict_le_self {μ : Measure X} (u : Lp ℝ 2 μ)
    (s : Set X) : cheegerEnergy (μ.restrict s) (Lp.restrictL2 μ s u) ≤ cheegerEnergy μ u := by
  by_cases hu : cheegerEnergy μ u = ∞
  · rw [hu]; exact le_top
  apply (cheegerEnergy_restrict_le u hu s).trans
  rw [(minimalRelaxedSlope_spec u hu).2]
  apply mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
  rw [← Lp.restrictL2_norm_sq]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
  exact ((Lp.restrictL2 μ s).le_opNorm _).trans
    ((mul_le_mul_of_nonneg_right (Lp.norm_restrictL2_le μ s) (norm_nonneg _)).trans_eq
      (one_mul _))

end MeasureTheory
namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [ProperSpace X] [Nonempty X]
  [MeasurableSpace X] [BorelSpace X]

theorem minimalRelaxedSlope_restrict_le {μ : Measure X} (u : Lp ℝ 2 μ)
    (hu : cheegerEnergy μ u ≠ ∞) (s : Set X) :
    minimalRelaxedSlope (Lp.restrictL2 μ s u) (cheegerEnergy_restrict_ne_top u hu s) ≤
      Lp.restrictL2 μ s (minimalRelaxedSlope u hu) :=
  minimalRelaxedSlope_le _ _ ((minimalRelaxedSlope_spec u hu).1.restrict s)

end MeasureTheory
