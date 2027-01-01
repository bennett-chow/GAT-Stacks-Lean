/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Sobolev.RelaxedSlope
import CheegerColdingNaber.MeasureTheory.LpVariance

/-! Passing a proved local upper-slope Poincare inequality to relaxed slopes. -/
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal
namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- An upper-slope Poincare estimate passes to every relaxed slope, with the
same dominated measures and the same constant. -/
theorem variance_le_energy_of_relaxedSlope
    (μ ν ρ : Measure X) [IsProbabilityMeasure ν] [IsFiniteMeasure ρ]
    {c d : ℝ≥0∞} (hc : c ≠ ⊤) (hd : d ≠ ⊤)
    (hν : ν ≤ c • μ) (hρ : ρ ≤ d • μ) {C : ℝ} (hC : 0 ≤ C)
    (hPI : ∀ (F : X → ℝ) (A : ℝ≥0), LipschitzWith A F →
      (∫ x, (F x - ∫ y, F y ∂ν) ^ 2 ∂ν) ≤
        C * ∫ x, (pointwiseLipschitz F x).toReal ^ 2 ∂ρ)
    {f g : Lp ℝ 2 μ} (hfg : IsRelaxedSlope μ f g) :
    (∫ x, (f x - ∫ y, f y ∂ν) ^ 2 ∂ν) ≤ C * ∫ x, g x ^ 2 ∂ρ := by
  obtain ⟨u, v, F, A, hF, hfu, hFv, hu, hv⟩ :=
    (isRelaxedSlope_iff_exists_sequence μ f g).mp hfg
  have huμ := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' u f).mp hu
  have hvμ := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' v g).mp hv
  have huν := tendsto_eLpNorm_zero_of_measure_le_smul hc hν huμ
  have hvρ := tendsto_eLpNorm_zero_of_measure_le_smul hd hρ hvμ
  have hvar := tendsto_integral_variance_of_eLpNorm_two
    (fun i => (Lp.memLp (u i)).of_measure_le_smul hc hν)
    ((Lp.memLp f).of_measure_le_smul hc hν) huν
  have henergy := DifferentialGeometry.Analysis.Integration.tendsto_integral_sq_of_eLpNorm_two
    (fun i => (Lp.memLp (v i)).of_measure_le_smul hd hρ)
    ((Lp.memLp g).of_measure_le_smul hd hρ) hvρ
  apply le_of_tendsto_of_tendsto' hvar (henergy.const_mul C)
  intro i
  have hfuν : F i =ᵐ[ν] u i :=
    (Measure.absolutelyContinuous_of_le_smul hν).ae_eq (hfu i)
  have hmean : (∫ y, F i y ∂ν) = ∫ y, u i y ∂ν := integral_congr_ae hfuν
  have hvariance : (∫ x, (u i x - ∫ y, u i y ∂ν) ^ 2 ∂ν) =
      ∫ x, (F i x - ∫ y, F i y ∂ν) ^ 2 ∂ν := by
    rw [hmean]
    exact integral_congr_ae (hfuν.symm.fun_comp fun t => (t - ∫ y, u i y ∂ν) ^ 2)
  rw [hvariance]
  apply (hPI (F i) (A i) (hF i)).trans
  apply mul_le_mul_of_nonneg_left _ hC
  apply integral_mono_ae ((hF i).memLp_pointwiseLipschitz_toReal.integrable_sq)
    (((Lp.memLp (v i)).of_measure_le_smul hd hρ).integrable_sq)
  have hbound : ∀ᵐ x ∂ρ, (pointwiseLipschitz (F i) x).toReal ≤ v i x := by
    exact (hFv i).filter_mono (Measure.absolutelyContinuous_of_le_smul hρ).ae_le
  filter_upwards [hbound] with x hx
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg hx 2
end MeasureTheory
