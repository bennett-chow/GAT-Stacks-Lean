/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.GeometricScaleCover
import RicciFlow.CheegerNaber2015.Stratification.TubeEstimates

/-! Converting dimension-sensitive covers on a geometric sequence into the full tube estimate. -/

noncomputable section

open Set MeasureTheory
open scoped NNReal ENNReal

namespace Metric

variable {M : Type*} [MetricSpace M] [MeasurableSpace M]

/-- A radius-r centered cover controls the full ambient t-neighborhood by balls of radius t+r. -/
theorem HasCenteredBallCover.measure_thickening {U : Set M} {r t C V : ℝ}
    (h : HasCenteredBallCover U r C) (μ : Measure M) (hV : 0 ≤ V)
    (hb : ∀ x ∈ U, μ (ball x (t + r)) ≤ ENNReal.ofReal V) :
    μ (thickening t U) ≤ ENNReal.ofReal (C * V) := by
  obtain ⟨S, hS, hcard, hc⟩ := h
  have hsub : thickening t U ⊆ ⋃ x ∈ S, ball x (t + r) := by
    intro z hz
    obtain ⟨y, hy, hzy⟩ := mem_thickening_iff.mp hz
    obtain ⟨x, hx, hyx⟩ := hc y hy
    exact mem_iUnion₂.mpr ⟨x, hx, (dist_triangle z y x).trans_lt (add_lt_add hzy hyx)⟩
  calc
    _ ≤ ∑ x ∈ S, μ (ball x (t + r)) := (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _x ∈ S, ENNReal.ofReal V := Finset.sum_le_sum (fun x hx => hb x (hS hx))
    _ = ENNReal.ofReal ((S.card : ℝ) * V) := by simp [ENNReal.ofReal_mul]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard hV)

/-- An O(r^(-k-η)) cover on an n-dimensional volume-growth space gives the exponent in (7.5). -/
theorem HasCenteredBallCover.volume_tube {U : Set M} {r D V η : ℝ} {n k : ℕ}
    (hr : 0 < r) (hV : 0 ≤ V)
    (h : HasCenteredBallCover U r (D * r ^ (-(k : ℝ) - η))) (μ : Measure M)
    (hb : ∀ x ∈ U, μ (ball x (2 * r)) ≤ ENNReal.ofReal (V * r ^ n)) :
    μ (thickening r U) ≤ ENNReal.ofReal (D * V) * ENNReal.ofReal (r ^ ((n : ℝ) - k - η)) := by
  have H := h.measure_thickening μ (mul_nonneg hV (pow_nonneg hr.le n))
    (by simpa only [two_mul] using hb)
  have hD : 0 ≤ D := by
    obtain ⟨S, _, hs, _⟩ := h
    exact nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans hs) (Real.rpow_pos_of_pos hr _)
  rw [← ENNReal.ofReal_mul (mul_nonneg hD hV)]
  refine H.trans_eq (congrArg ENNReal.ofReal ?_)
  rw [show (n : ℝ) - k - η = (-(k : ℝ) - η) + n by ring, Real.rpow_add hr, Real.rpow_natCast]
  ring

/-- For every radius below the initial one there is a larger ladder radius within factor 1/γ. -/
theorem exists_geometricRadius_near {a γ r : ℝ≥0} (ha : 0 < a) (hγ : 0 < γ)
    (hγ₁ : γ < 1) (hr : 0 < r) (hra : r ≤ a) :
    ∃ j, r ≤ geometricRadius a γ j ∧ γ * geometricRadius a γ j < r := by
  obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near_of_lt_one (div_pos hr ha)
    ((div_le_one ha).mpr hra) hγ hγ₁
  refine ⟨j, (div_le_iff₀ ha).mp hj', ?_⟩
  simpa only [geometricRadius, pow_succ', mul_assoc] using (lt_div_iff₀ ha).mp hj

/-- The tube bound on the geometric ladder and the volume of the unit neighborhood control
all radii in (7.5). The constant is explicit and independent of the radius. -/
theorem hasQuantitativeStratumTubeBound_of_geometric_bounds [ProperSpace M]
    (μ : Measure M) (U : Set M) {k n : ℕ} {ε η V D : ℝ} {a γ : ℝ≥0}
    (ha : 0 < a) (hγ : 0 < γ) (hγ₁ : γ < 1) (hV : 0 ≤ V) (hD : 0 ≤ D)
    (hα : 0 ≤ (n : ℝ) - k - η) (hlarge : μ (thickening 1 U) ≤ ENNReal.ofReal V)
    (hsmall : ∀ j, let R := geometricRadius a γ j
      μ (thickening R (quantitativeStratum k ε R M ∩ U)) ≤
        ENNReal.ofReal D * ENNReal.ofReal ((R : ℝ) ^ ((n : ℝ) - k - η))) :
    let α := (n : ℝ) - k - η
    HasQuantitativeStratumTubeBound μ U n k ε η
      (max (D * ((γ : ℝ)⁻¹ ^ α)) (V * ((a : ℝ)⁻¹ ^ α))) := by
  intro α r hr hr₁
  have hγp : (0 : ℝ) < γ := hγ
  have hap : (0 : ℝ) < a := ha
  have hrp : (0 : ℝ) < r := hr
  have hm (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
      ENNReal.ofReal x * ENNReal.ofReal (y * z) = ENNReal.ofReal (x * y) * ENNReal.ofReal z := by
    rw [ENNReal.ofReal_mul hy, ENNReal.ofReal_mul hx, mul_assoc]
  by_cases hra : r ≤ a
  · obtain ⟨j, hj, hj'⟩ := exists_geometricRadius_near ha hγ hγ₁ hr hra
    let R := geometricRadius a γ j
    have hsub := quantitativeStratum_mono_radius (X := M) k ε hj
    have hh : μ (thickening r (quantitativeStratum k ε r M ∩ U)) ≤
        μ (thickening R (quantitativeStratum k ε R M ∩ U)) := measure_mono
      ((thickening_subset_of_subset _ (inter_subset_inter_left _ hsub)).trans
        (thickening_mono hj _))
    have hR : (R : ℝ) ≤ (γ : ℝ)⁻¹ * r := by
      rw [← div_eq_inv_mul, le_div_iff₀ hγp, mul_comm]
      exact hj'.le
    calc
      _ ≤ _ := hh.trans (hsmall j)
      _ ≤ ENNReal.ofReal D * ENNReal.ofReal (((γ : ℝ)⁻¹ * r) ^ α) :=
        mul_le_mul_right (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow R.property hR hα)) _
      _ = ENNReal.ofReal (D * ((γ : ℝ)⁻¹ ^ α)) * ENNReal.ofReal ((r : ℝ) ^ α) := by
        rw [Real.mul_rpow (inv_nonneg.mpr hγp.le) hrp.le, hm _ _ _ hD (by positivity)]
      _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _
  · have hsub := (thickening_subset_of_subset (r : ℝ) (inter_subset_right (s := quantitativeStratum
        k ε r M) (t := U))).trans (thickening_mono (show (r : ℝ) ≤ 1 from hr₁) _)
    have har : 1 ≤ (a : ℝ)⁻¹ * r := by
      rw [← div_eq_inv_mul, one_le_div hap]; exact le_of_not_ge hra
    have hpow := Real.one_le_rpow har hα
    calc
      _ ≤ ENNReal.ofReal V := (measure_mono hsub).trans hlarge
      _ ≤ ENNReal.ofReal V * ENNReal.ofReal (((a : ℝ)⁻¹ * r) ^ α) :=
        le_mul_of_one_le_right (show 0 ≤ ENNReal.ofReal V from zero_le)
          (by simpa using ENNReal.ofReal_le_ofReal hpow)
      _ = ENNReal.ofReal (V * ((a : ℝ)⁻¹ ^ α)) * ENNReal.ofReal ((r : ℝ) ^ α) := by
        rw [Real.mul_rpow (inv_nonneg.mpr hap.le) hrp.le, hm _ _ _ hV (by positivity)]
      _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _

end Metric
