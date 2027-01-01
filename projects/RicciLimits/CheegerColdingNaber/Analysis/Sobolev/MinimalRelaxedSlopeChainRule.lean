/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Sobolev.MinimalRelaxedSlopeLocality
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Equality in the chain rule for nondecreasing C1 Lipschitz maps. -/
noncomputable section
open Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology
namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ]

/-- A nondecreasing C1 Lipschitz composition has the exact minimal relaxed
slope given by its derivative times the original minimal slope. -/
theorem IsMinimalRelaxedSlope.chain_rule_of_monotone {f g : Lp ℝ 2 μ}
    (hf : IsMinimalRelaxedSlope μ f g) {ψ : ℝ → ℝ} {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (hψ0 : ψ 0 = 0) (hC : ContDiff ℝ 1 ψ) (hm : Monotone ψ)
    (z : Lp ℝ 2 μ) (hz : z =ᵐ[μ] fun x => deriv ψ (f x) * g x) :
    IsMinimalRelaxedSlope μ (hψ.compLp hψ0 f) z := by
  have hd := (contDiff_one_iff_deriv.mp hC).1
  have hdnonneg (t : ℝ) : 0 ≤ deriv ψ t := hm.deriv_nonneg
  have hdbound (t : ℝ) : deriv ψ t ≤ (K : ℝ) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hdnonneg t)] using
      (norm_deriv_le_of_lipschitz (x₀ := t) hψ)
  let c : ℝ := K + 1
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  let φ (t : ℝ) : ℝ := c * t - ψ t
  have hφ : LipschitzWith (‖c‖₊ + K) φ := by
    simpa only [φ, smul_eq_mul] using (lipschitzWith_smul c).sub hψ
  have hφ0 : φ 0 = 0 := by simp only [φ, mul_zero, hψ0, sub_self]
  have hφC : ContDiff ℝ 1 φ := (contDiff_const.mul contDiff_id).sub hC
  have hφd (t : ℝ) : deriv φ t = c - deriv ψ t := by
    have hh := ((hasDerivAt_id t).const_mul c).sub (hd t).hasDerivAt
    change HasDerivAt φ (c * 1 - deriv ψ t) t at hh
    simpa only [mul_one] using hh.deriv
  have hφdn (t : ℝ) : 0 ≤ c - deriv ψ t := by dsimp only [c]; linarith [hdbound t]
  let u := hψ.compLp hψ0 f
  let v := hφ.compLp hφ0 f
  have hu : IsRelaxedSlope μ u z := hf.1.chain_rule hψ hψ0 hC z (by
    simpa only [abs_of_nonneg (hdnonneg _)] using hz)
  have hv : IsRelaxedSlope μ v (c • g - z) := by
    apply hf.1.chain_rule hφ hφ0 hφC (c • g - z)
    filter_upwards [Lp.coeFn_sub (c • g) z, Lp.coeFn_smul c g, hz] with x h1 h2 h3
    simp only [h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul, h3,
      hφd, abs_of_nonneg (hφdn _)]
    ring
  have hsum : u + v = c • f := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add u v, hψ.coeFn_compLp hψ0 f,
      hφ.coeFn_compLp hφ0 f, Lp.coeFn_smul c f] with x h1 h2 h3 h4
    change u x = ψ (f x) at h2
    change v x = φ (f x) at h3
    simp only [h1, Pi.add_apply, h2, h3, h4, Pi.smul_apply, smul_eq_mul, φ]
    ring
  let du : relaxedSlopeDomain μ := ⟨u, ⟨z, hu⟩⟩
  let dv : relaxedSlopeDomain μ := ⟨v, ⟨c • g - z, hv⟩⟩
  let q := minimalRelaxedSlope μ du
  let r := minimalRelaxedSlope μ dv
  have hq := isMinimalRelaxedSlope_minimalRelaxedSlope μ du
  have hr := isMinimalRelaxedSlope_minimalRelaxedSlope μ dv
  change IsMinimalRelaxedSlope μ u q at hq
  change IsMinimalRelaxedSlope μ v r at hr
  have hcs : IsMinimalRelaxedSlope μ (c • f) (c • g) := by
    simpa only [abs_of_nonneg hc] using hf.smul c
  have hqr : IsRelaxedSlope μ (c • f) (q + r) := by
    rw [← hsum]
    exact hq.1.add hr.1
  have heq : q = z := by
    apply Lp.ext
    filter_upwards [hq.ae_le hu, hr.ae_le hv, hcs.ae_le hqr,
      Lp.coeFn_add q r, Lp.coeFn_sub (c • g) z]
      with x h1 h2 h3 h4 h5
    simp only [h4, h5, Pi.add_apply, Pi.sub_apply] at h2 h3
    linarith
  exact heq ▸ hq
end MeasureTheory
