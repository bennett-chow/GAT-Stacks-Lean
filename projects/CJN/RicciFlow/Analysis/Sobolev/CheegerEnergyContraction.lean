/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Sobolev.CheegerEnergy
import RicciFlow.Topology.MetricSpace.AsymptoticLipschitzCalculus

/-! Normal contractions act on actual L2 classes and decrease Cheeger energy.
The proof uses the maximal lower semicontinuous minorant property and the
pointwise local-slope chain inequality. It does not assume a weak gradient or
quadraticity of the energy. -/

noncomputable section
open Set Filter Metric
open scoped Topology ENNReal NNReal BoundedContinuousFunction
namespace LipschitzWith
variable {X : Type*} [MeasurableSpace X] {μ : MeasureTheory.Measure X}
open MeasureTheory

theorem compLp_toLp_real {ψ : ℝ → ℝ} {K : ℝ≥0} (hψ : LipschitzWith K ψ)
    (h0 : ψ 0 = 0) {f : X → ℝ} (hf : MemLp f 2 μ) :
    hψ.compLp h0 (hf.toLp f) = (hψ.comp_memLp h0 hf).toLp (ψ ∘ f) := by
  apply Lp.ext
  filter_upwards [hψ.coeFn_compLp h0 (hf.toLp f), hf.coeFn_toLp,
    (hψ.comp_memLp h0 hf).coeFn_toLp] with x h₁ h₂ h₃
  calc
    _ = ψ ((hf.toLp f) x) := h₁
    _ = ψ (f x) := congrArg ψ h₂
    _ = _ := h₃.symm
end LipschitzWith

namespace MeasureTheory
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

theorem lipschitzPreEnergy_comp_le {μ : Measure X} {ψ : ℝ → ℝ}
    (hψ : LipschitzWith 1 ψ) (f : X → ℝ) :
    lipschitzPreEnergy μ (ψ ∘ f) ≤ lipschitzPreEnergy μ f := by
  unfold lipschitzPreEnergy
  gcongr 1
  apply lintegral_mono
  intro x
  apply pow_le_pow_left'
  simpa only [ENNReal.coe_one, one_mul] using asymptoticLipschitz_comp_le hψ f x

theorem cheegerEnergy_compLp_le {μ : Measure X} {ψ : ℝ → ℝ}
    (hψ : LipschitzWith 1 ψ) (h0 : ψ 0 = 0) (u : Lp ℝ 2 μ) :
    cheegerEnergy μ (hψ.compLp h0 u) ≤ cheegerEnergy μ u := by
  have hlsc : LowerSemicontinuous (fun v : Lp ℝ 2 μ => cheegerEnergy μ (hψ.compLp h0 v)) :=
    (lowerSemicontinuous_cheegerEnergy μ).comp (hψ.continuous_compLp h0)
  have hbound (v : Lp ℝ 2 μ) :
      cheegerEnergy μ (hψ.compLp h0 v) ≤ boundedLipschitzEnergy μ v := by
    unfold boundedLipschitzEnergy
    refine le_iInf fun f => le_iInf fun K => le_iInf fun hK =>
      le_iInf fun hf => le_iInf fun he => ?_
    rw [← he, hψ.compLp_toLp_real h0 hf]
    let g : X →ᵇ ℝ := f.comp ψ hψ
    have hg : LipschitzWith K g := by
      change LipschitzWith K (ψ ∘ f)
      simpa only [one_mul] using hψ.comp hK
    exact (cheegerEnergy_le_lipschitzPreEnergy g hg (hψ.comp_memLp h0 hf)).trans
      (lipschitzPreEnergy_comp_le hψ f)
  exact le_lowerSemicontinuousRelaxation hlsc hbound u
end MeasureTheory
