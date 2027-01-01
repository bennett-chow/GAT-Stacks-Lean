/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Sobolev.RelaxedSlopeCalculus
import RicciFlow.Analysis.Sobolev.CheegerEnergyContraction
import RicciFlow.Topology.MetricSpace.LocalSlopeComposition
import RicciFlow.MeasureTheory.Function.MeasurableL2Multiplier

/-!
# The C1 chain bound for actual relaxed slopes

For a globally Lipschitz C1 scalar map fixing zero, multiply an actual relaxed
slope by the absolute derivative evaluated at the original L2 function.
This gives an actual relaxed slope of the composed class. The proof uses
actual Lipschitz recovery, an almost-everywhere subsequence, the local
derivative slope bound and strong bounded measurable multiplication.
Pointwise minimality gives the canonical chain inequality on proper spaces.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ENNReal NNReal BoundedContinuousFunction
namespace MeasureTheory
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

theorem IsRelaxedSlope.exists_C1_chain {μ : Measure X} {u G : Lp ℝ 2 μ}
    (hG : IsRelaxedSlope μ u G) {ψ : ℝ → ℝ} {K : ℝ≥0}
    (hψ : ContDiff ℝ 1 ψ) (hK : LipschitzWith K ψ) (h0 : ψ 0 = 0) :
    ∃ H : Lp ℝ 2 μ, IsRelaxedSlope μ (hK.compLp h0 u) H ∧
      ∀ᵐ x ∂μ, H x = |deriv ψ (u x)| * G x := by
  obtain ⟨f, L, hL, hf, v, hslope, hflim, hvlim⟩ := hG.exists_lipschitz_approximation
  obtain ⟨φ, hφ, hpoint⟩ := (tendstoInMeasure_of_tendsto_Lp hflim).exists_seq_tendsto_ae
  have hpoint' : ∀ᵐ x ∂μ, Tendsto (fun n => f (φ n) x) atTop (𝓝 (u x)) := by
    filter_upwards [hpoint, countable_iInter_mem.mpr (fun n => (hf (φ n)).coeFn_toLp)]
      with x hx he
    exact hx.congr' (Eventually.of_forall fun n => mem_iInter.mp he n)
  have hderiv (y : ℝ) : |deriv ψ y| ≤ K := norm_deriv_le_of_lipschitz hK
  have ha (n : ℕ) : MemLp (fun x => |deriv ψ (f (φ n) x)|) ∞ μ :=
    memLp_top_of_bound
      ((hψ.continuous_deriv_one.abs.comp (f (φ n)).continuous).aestronglyMeasurable)
      K (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs, abs_abs] using hderiv _)
  have hb : MemLp (fun x => |deriv ψ (u x)|) ∞ μ :=
    memLp_top_of_bound
      (hψ.continuous_deriv_one.abs.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u))
      K (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs, abs_abs] using hderiv _)
  let a (n : ℕ) := (ha n).toLp (fun x => |deriv ψ (f (φ n) x)|)
  let b := hb.toLp (fun x => |deriv ψ (u x)|)
  have haBound (n : ℕ) : ∀ᵐ x ∂μ, |a n x| ≤ K := by
    filter_upwards [(ha n).coeFn_toLp] with x hx
    rw [show a n x = |deriv ψ (f (φ n) x)| from hx, abs_abs]
    exact hderiv _
  have haLim : ∀ᵐ x ∂μ, Tendsto (fun n => a n x) atTop (𝓝 (b x)) := by
    filter_upwards [hpoint', countable_iInter_mem.mpr (fun n => (ha n).coeFn_toLp),
      hb.coeFn_toLp] with x hx he hb'
    have he' (n : ℕ) : a n x = |deriv ψ (f (φ n) x)| := mem_iInter.mp he n
    simpa only [he', show b x = |deriv ψ (u x)| from hb', Function.comp_def] using
      (hψ.continuous_deriv_one.abs.tendsto (u x)).comp hx
  have hvlim' : Tendsto (fun n => v (φ n)) atTop (𝓝 G) := hvlim.comp hφ.tendsto_atTop
  have hmul := Lp.tendsto_mulL2_of_ae_tendsto a b haBound haLim hvlim'
  let H := Lp.mulL2 b G
  refine ⟨H, ?_, ?_⟩
  · have hfirst : Tendsto (fun n => hK.compLp h0 ((hf (φ n)).toLp (f (φ n))))
        atTop (𝓝 (hK.compLp h0 u)) :=
      ((hK.continuous_compLp h0).tendsto u).comp (hflim.comp hφ.tendsto_atTop)
    apply (isClosed_relaxedSlopePairs μ).mem_of_tendsto (hfirst.prodMk_nhds hmul)
    apply Eventually.of_forall
    intro n
    apply subset_closure
    refine ⟨(f (φ n)).comp ψ hK, K * L (φ n), hK.comp (hL (φ n)),
      hK.comp_memLp h0 (hf (φ n)), (hK.compLp_toLp_real h0 (hf (φ n))).symm, ?_⟩
    filter_upwards [hslope (φ n), Lp.coeFn_mulL2 (a n) (v (φ n)),
      (ha n).coeFn_toLp] with x hx hy hz
    have hchain := asymptoticLipschitz_comp_le_deriv hψ (hL (φ n)) x
    have ht := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (asymptoticLipschitz_ne_top (hL (φ n)) x)) hchain
    simp only [ENNReal.toReal_mul, ENNReal.coe_toReal, coe_nnnorm, Real.norm_eq_abs] at ht
    change (asymptoticLipschitz (ψ ∘ f (φ n)) x).toReal ≤ (Lp.mulL2 (a n) (v (φ n))) x
    rw [hy, show a n x = |deriv ψ (f (φ n) x)| from hz]
    exact ht.trans (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
  · filter_upwards [Lp.coeFn_mulL2 b G, hb.coeFn_toLp] with x hx hy
    exact hx.trans (by rw [show b x = |deriv ψ (u x)| from hy])

end MeasureTheory

namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [ProperSpace X] [Nonempty X]
  [MeasurableSpace X] [BorelSpace X]

theorem minimalRelaxedSlope_C1_chain_le {μ : Measure X} (u : Lp ℝ 2 μ)
    (hu : cheegerEnergy μ u ≠ ∞) {ψ : ℝ → ℝ} {K : ℝ≥0}
    (hψ : ContDiff ℝ 1 ψ) (hK : LipschitzWith K ψ) (h0 : ψ 0 = 0) :
    ∀ᵐ x ∂μ, minimalRelaxedSlope (hK.compLp h0 u)
      (((minimalRelaxedSlope_spec u hu).1.compLp hK h0).cheegerEnergy_ne_top) x ≤
        |deriv ψ (u x)| * minimalRelaxedSlope u hu x := by
  obtain ⟨H, hH, hcoef⟩ := (minimalRelaxedSlope_spec u hu).1.exists_C1_chain hψ hK h0
  have hle := minimalRelaxedSlope_le (hK.compLp h0 u)
    (((minimalRelaxedSlope_spec u hu).1.compLp hK h0).cheegerEnergy_ne_top) hH
  filter_upwards [(Lp.coeFn_le _ _).mpr hle, hcoef] with x hx hy
  exact hx.trans_eq hy

end MeasureTheory
