/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Sobolev.RelaxedSlopePointwise
import RicciFlow.Analysis.Sobolev.CheegerEnergyHomogeneity

/-!
# Scalar and additive calculus for actual relaxed slopes

Actual Lipschitz postcomposition, scalar multiplication, addition and
subtraction preserve the relaxed-slope relation with their natural bounds.
The finite-energy domain is linear; the canonical slope is exactly homogeneous.
On proper metric Borel spaces, pointwise minimality also gives its triangle
and Lipschitz chain inequalities. Quadraticity and locality are not assumed.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ENNReal NNReal BoundedContinuousFunction
namespace MeasureTheory
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

theorem IsRelaxedSlope.compLp {μ : Measure X} {u G : Lp ℝ 2 μ}
    (hG : IsRelaxedSlope μ u G) {ψ : ℝ → ℝ} {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (h0 : ψ 0 = 0) :
    IsRelaxedSlope μ (hψ.compLp h0 u) ((K : ℝ) • G) := by
  let T (p : Lp ℝ 2 μ × Lp ℝ 2 μ) := (hψ.compLp h0 p.1, (K : ℝ) • p.2)
  have hc : Continuous T :=
    ((hψ.continuous_compLp h0).comp continuous_fst).prodMk
      ((continuous_const (y := (K : ℝ))).smul continuous_snd)
  have hs := (isClosed_relaxedSlopePairs μ).preimage hc
  apply closure_minimal (s := boundedLipschitzSlopePairs μ)
    (t := {p | IsRelaxedSlope μ (T p).1 (T p).2}) ?_ hs hG
  rintro p ⟨f, L, hL, hf, he, hF⟩
  apply subset_closure
  refine ⟨f.comp ψ hψ, K * L, hψ.comp hL, hψ.comp_memLp h0 hf, ?_, ?_⟩
  · change (hψ.comp_memLp h0 hf).toLp (ψ ∘ f) = hψ.compLp h0 p.1
    rw [← he, hψ.compLp_toLp_real h0 hf]
  · filter_upwards [hF, Lp.coeFn_smul (K : ℝ) p.2] with x hx hy
    have hh := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (asymptoticLipschitz_ne_top hL x))
      (asymptoticLipschitz_comp_le hψ f x)
    simp only [ENNReal.toReal_mul, ENNReal.coe_toReal] at hh
    change (asymptoticLipschitz (ψ ∘ f) x).toReal ≤ ((K : ℝ) • p.2) x
    rw [hy, Pi.smul_apply, smul_eq_mul]
    exact hh.trans (mul_le_mul_of_nonneg_left hx K.coe_nonneg)

theorem IsRelaxedSlope.const_smul {μ : Measure X} {u G : Lp ℝ 2 μ}
    (hG : IsRelaxedSlope μ u G) (c : ℝ) :
    IsRelaxedSlope μ (c • u) (|c| • G) := by
  have hh := hG.compLp (lipschitzWith_smul c : LipschitzWith ‖c‖₊ (fun x : ℝ => c • x))
    (smul_zero c)
  have he : (lipschitzWith_smul c : LipschitzWith ‖c‖₊ (fun x : ℝ => c • x)).compLp
      (smul_zero c) u = c • u := by
    apply Lp.ext
    filter_upwards [(lipschitzWith_smul c : LipschitzWith ‖c‖₊
      (fun x : ℝ => c • x)).coeFn_compLp (smul_zero c) u, Lp.coeFn_smul c u] with x hx hy
    exact hx.trans hy.symm
  simpa only [he, coe_nnnorm, Real.norm_eq_abs] using hh

theorem IsRelaxedSlope.add {μ : Measure X} {u v G H : Lp ℝ 2 μ}
    (hG : IsRelaxedSlope μ u G) (hH : IsRelaxedSlope μ v H) :
    IsRelaxedSlope μ (u + v) (G + H) := by
  have hmid := convex_relaxedSlopePairs μ (show (u, G) ∈ _ from hG)
    (show (v, H) ∈ _ from hH) (a := (1/2 : ℝ)) (b := (1/2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  change IsRelaxedSlope μ ((1/2 : ℝ) • u + (1/2 : ℝ) • v)
    ((1/2 : ℝ) • G + (1/2 : ℝ) • H) at hmid
  have hh := hmid.const_smul 2
  norm_num only [abs_of_pos (by norm_num : (0 : ℝ) < 2), smul_add, smul_smul,
    show (2 : ℝ) * (1/2) = 1 by norm_num, one_smul] at hh
  exact hh

theorem IsRelaxedSlope.sub {μ : Measure X} {u v G H : Lp ℝ 2 μ}
    (hG : IsRelaxedSlope μ u G) (hH : IsRelaxedSlope μ v H) :
    IsRelaxedSlope μ (u - v) (G + H) := by
  have hn := hH.const_smul (-1)
  simp only [neg_smul, one_smul, abs_neg, abs_one] at hn
  simpa only [sub_eq_add_neg] using hG.add hn

section Minimal
variable [OpensMeasurableSpace X]

theorem cheegerEnergy_add_ne_top {μ : Measure X} {u v : Lp ℝ 2 μ}
    (hu : cheegerEnergy μ u ≠ ∞) (hv : cheegerEnergy μ v ≠ ∞) :
    cheegerEnergy μ (u + v) ≠ ∞ :=
  ((minimalRelaxedSlope_spec u hu).1.add (minimalRelaxedSlope_spec v hv).1).cheegerEnergy_ne_top

theorem cheegerEnergy_smul_ne_top {μ : Measure X} {u : Lp ℝ 2 μ}
    (hu : cheegerEnergy μ u ≠ ∞) (c : ℝ) : cheegerEnergy μ (c • u) ≠ ∞ :=
  ((minimalRelaxedSlope_spec u hu).1.const_smul c).cheegerEnergy_ne_top

theorem minimalRelaxedSlope_const_smul {μ : Measure X} (u : Lp ℝ 2 μ)
    (hu : cheegerEnergy μ u ≠ ∞) (c : ℝ) :
    minimalRelaxedSlope (c • u) (cheegerEnergy_smul_ne_top hu c) =
      |c| • minimalRelaxedSlope u hu := by
  symm
  apply (minimalRelaxedSlope_eq_iff _ _ _).mpr
  refine ⟨(minimalRelaxedSlope_spec u hu).1.const_smul c, ?_⟩
  rw [cheegerEnergy_smul, (minimalRelaxedSlope_spec u hu).2, norm_smul,
    Real.norm_eq_abs, abs_abs, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
  have hc : ENNReal.ofReal (|c| ^ 2) = (‖c‖₊ : ℝ≥0∞)^2 := by
    rw [ENNReal.ofReal_pow (abs_nonneg _), ← Real.norm_eq_abs, ofReal_norm, enorm_eq_nnnorm]
  rw [hc]
  ring

end Minimal
end MeasureTheory

namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [ProperSpace X] [Nonempty X]
  [MeasurableSpace X] [BorelSpace X]

theorem minimalRelaxedSlope_add_le {μ : Measure X} (u v : Lp ℝ 2 μ)
    (hu : cheegerEnergy μ u ≠ ∞) (hv : cheegerEnergy μ v ≠ ∞) :
    minimalRelaxedSlope (u + v) (cheegerEnergy_add_ne_top hu hv) ≤
      minimalRelaxedSlope u hu + minimalRelaxedSlope v hv :=
  minimalRelaxedSlope_le (u + v) _
    ((minimalRelaxedSlope_spec u hu).1.add (minimalRelaxedSlope_spec v hv).1)

theorem minimalRelaxedSlope_compLp_le {μ : Measure X} (u : Lp ℝ 2 μ)
    (hu : cheegerEnergy μ u ≠ ∞) {ψ : ℝ → ℝ} {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (h0 : ψ 0 = 0) :
    minimalRelaxedSlope (hψ.compLp h0 u)
      (((minimalRelaxedSlope_spec u hu).1.compLp hψ h0).cheegerEnergy_ne_top) ≤
        (K : ℝ) • minimalRelaxedSlope u hu :=
  minimalRelaxedSlope_le _ _ ((minimalRelaxedSlope_spec u hu).1.compLp hψ h0)

end MeasureTheory
