/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularityScale.Moments
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Negative moments of an extended geometric radius

The comparison includes radius zero and infinity. Truncating the radius
from below, and above by two, reduces the result to the real-valued
subcritical moment estimate. Fatou's lemma retains all contributions
from a potentially singular locus.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace DifferentialGeometry.RegularityScale
variable {X : Type*} [MeasurableSpace X]

theorem lintegral_negative_rpow_le_of_sublevel (μ : Measure X) {ρ : X → ℝ≥0∞}
    (hρ : Measurable ρ) {p q : ℝ} (hq : 0 < q) (hqp : q < p) (A : ℝ≥0∞)
    (hsub : ∀ r : ℝ, 0 < r → r ≤ 1 →
      μ {x | ρ x ≤ ENNReal.ofReal r} ≤ A * ENNReal.ofReal (r ^ (2 * p))) :
    ∫⁻ x, (ρ x) ^ (-(2*q)) ∂μ ≤ μ univ + A * ENNReal.ofReal (q / (p - q)) := by
  let S (x : X) := min (ρ x) 2
  let T (N : ℕ) (x : X) := max (S x).toReal (1 / ((N : ℝ) + 1))
  let K (N : ℕ) (x : X) := 1 / (T N x) ^ 2
  let F (N : ℕ) (x : X) := ENNReal.ofReal (K N x ^ q)
  have hS : Measurable S := hρ.min measurable_const
  have hT (N : ℕ) : Measurable (T N) := hS.ennreal_toReal.max measurable_const
  have ht (N : ℕ) (x : X) : 0 < T N x := (by positivity : 0 < 1 / ((N : ℝ)+1)).trans_le
    (le_max_right _ _)
  have hK (N : ℕ) : Measurable (K N) := measurable_const.div ((hT N).pow_const 2)
  have hK0 (N : ℕ) (x : X) : 0 ≤ K N x := one_div_nonneg.mpr (sq_nonneg _)
  have hF (N : ℕ) : Measurable (F N) := ((hK N).pow_const q).ennreal_ofReal
  have hsfin (x : X) : S x ≠ ⊤ := (min_le_right _ (2 : ℝ≥0∞)).trans_lt (by norm_num) |>.ne
  have hN (N : ℕ) : ∫⁻ x, F N x ∂μ ≤ μ univ + A * ENNReal.ofReal (q / (p - q)) := by
    apply lintegral_rpow_le_of_scale_sublevel μ (hK N).aemeasurable (hK0 N) (ht N)
      (fun _ => le_rfl) hq hqp A
    intro r hr hr1
    apply (measure_mono ?_).trans (hsub r hr hr1)
    intro x hx
    have hle : (S x).toReal ≤ r := (le_max_left _ _).trans hx
    have hle' : min (ρ x) 2 ≤ ENNReal.ofReal r := by
      change S x ≤ _
      rw [← ENNReal.ofReal_toReal (hsfin x)]
      exact ENNReal.ofReal_le_ofReal hle
    exact (min_le_iff.mp hle').resolve_right (not_le.mpr (by
      calc
        ENNReal.ofReal r ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hr1
        _ < 2 := by norm_num))
  have hlim (x : X) : Tendsto (fun N => F N x) atTop (𝓝 ((S x) ^ (-(2*q)))) := by
    have htend : Tendsto (fun N => T N x) atTop (𝓝 (S x).toReal) := by
      simpa only [T, max_eq_left ENNReal.toReal_nonneg] using
        (tendsto_const_nhds (x := (S x).toReal)).max tendsto_one_div_add_atTop_nhds_zero_nat
    have he (N : ℕ) : F N x = ENNReal.ofReal (T N x) ^ (-(2*q)) := by
      rw [ENNReal.ofReal_rpow_of_pos (ht N x)]
      change ENNReal.ofReal ((1 / T N x ^ 2) ^ q) = _
      rw [Real.rpow_neg (ht N x).le, Real.rpow_mul (ht N x).le, Real.rpow_two, one_div,
        Real.inv_rpow (sq_nonneg _)]
    simp_rw [he]
    have hbase := ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend
    rw [ENNReal.ofReal_toReal (hsfin x)] at hbase
    exact ENNReal.continuous_rpow_const.continuousAt.tendsto.comp hbase
  calc
    _ ≤ ∫⁻ x, liminf (fun N => F N x) atTop ∂μ := lintegral_mono fun x => by
      rw [(hlim x).liminf_eq, ENNReal.rpow_neg, ENNReal.rpow_neg]
      exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow (min_le_left _ _) (by positivity))
    _ ≤ liminf (fun N => ∫⁻ x, F N x ∂μ) atTop := lintegral_liminf_le hF
    _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall hN)

end DifferentialGeometry.RegularityScale
