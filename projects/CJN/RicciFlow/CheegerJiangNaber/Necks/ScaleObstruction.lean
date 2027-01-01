/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Necks.Geometry
import RicciFlow.MeasureTheory.Measure.FiniteGrowth

/-! Degenerate large-radius neck data and the need for an upper test scale.

These results check the metric/measure obstruction. They do not construct the
complete smooth sphere presentation of a `NeckRegion`; that geometric example
is documented separately in the source review.
-/

noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal NNReal
namespace CheegerJiangNaber
variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]

/-- A regression model for the vacuous large-removal-radius regime. -/
def NeckGeometry.singleCenterOfSaturatedBall (n k : ℕ) (δ ρ : ℝ≥0) (η : ℝ) (p : X)
    (K : ℝ) (hK : K ≤ 0) (hKδ : -((δ : ℝ) ^ 2) ≤ K)
    (hball : ball p 2 = univ) (hlarge : δ⁻¹ < ρ)
    (hpinch : VolumeRatioPinched (volumeRatio n K p δ⁻¹)
      (volumeRatio n K p (δ * ρ)) (δ ^ 2)) :
    NeckGeometry n k δ η p where
  comparisonCurvature := K
  comparison_nonpos := hK
  comparison_lower := hKδ
  centers := {p}
  closed_centers_in_ball := isClosed_singleton.preimage continuous_subtype_val
  centers_subset := by rw [hball]; exact subset_univ _
  base_mem := by simp
  radius := fun _ => ρ
  continuous_radius := continuous_const
  disjoint := by
    intro x y hxy
    have hx : (x : X) = p := mem_singleton_iff.mp x.property
    have hy : (y : X) = p := mem_singleton_iff.mp y.property
    exact (hxy (Subtype.ext (hx.trans hy.symm))).elim
  balls_subset := by intro x; rw [hball]; exact subset_univ _
  pinched := by
    intro x
    have hx : (x : X) = p := mem_singleton_iff.mp x.property
    simpa only [hx] using hpinch
  axes := fun _ _ => {p}
  symmetric := by
    intro x r _ hρ hr
    exact (not_le_of_gt hlarge (hρ.trans hr)).elim
  not_more_symmetric := by
    intro x r _ hρ hr
    exact (not_le_of_gt hlarge (hρ.trans hr)).elim
  axis_near_centers := by
    intro x r hr _ _ y hy
    have hy' : y = p := mem_singleton_iff.mp hy
    subst y
    apply mem_thickening_iff.mpr
    refine ⟨p, by simp, ?_⟩
    simpa only [dist_self] using mul_pos (show (0 : ℝ) < neckTau n by exact_mod_cast neckTau_pos n)
      (show (0 : ℝ) < r by exact_mod_cast hr)
  centers_near_axis := by
    intro x r hr _ _ y hy
    have hy' : y = p := mem_singleton_iff.mp hy.1
    subst y
    apply mem_thickening_iff.mpr
    refine ⟨p, by simp, ?_⟩
    simpa only [dist_self] using mul_pos (show (0 : ℝ) < neckTau n by exact_mod_cast neckTau_pos n)
      (show (0 : ℝ) < r by exact_mod_cast hr)
  lipschitz_radius := by intro x y; simp

omit [ProperSpace X] in
/-- Choosing removal radius δ⁻² makes the two pinched scales identical. -/
theorem volumeRatioPinched_inverseSquare (n : ℕ) (K : ℝ) (p : X) {δ : ℝ≥0} (hδ : 0 < δ)
    (hfin : volumeRatio n K p δ⁻¹ ≠ ⊤) :
    VolumeRatioPinched (volumeRatio n K p δ⁻¹)
      (volumeRatio n K p (δ * (δ⁻¹) ^ 2)) (δ ^ 2) := by
  have heq : δ * (δ⁻¹) ^ 2 = δ⁻¹ := by field_simp
  rw [heq]
  exact ⟨ENNReal.lt_add_right hfin (by positivity), ENNReal.lt_add_right hfin (by positivity)⟩

/-- For δ < 1 the symmetry-testing interval is empty at removal radius δ⁻². -/
theorem inverse_lt_inverse_sq {δ : ℝ≥0} (hδ : 0 < δ) (hδ1 : δ < 1) :
    δ⁻¹ < (δ⁻¹) ^ 2 := by
  have h1 : 1 < δ⁻¹ := (one_lt_inv₀ hδ).mpr hδ1
  have hb := mul_lt_mul_of_pos_left h1 (inv_pos.mpr hδ)
  simpa only [mul_one, pow_two] using hb

omit [ProperSpace X] in
/-- A single positive-radius center has finite total packing mass. -/
theorem neckPackingMeasure_singleton_lt_top (k : ℕ) (p : X) {ρ : ℝ≥0} (hρ : 0 < ρ) :
    neckPackingMeasure k {p} (fun _ => ρ) univ < ⊤ := by
  rw [neckPackingMeasure_univ]
  have hz : zeroRadiusCenters ({p} : Set X) (fun _ => ρ) = ∅ := by
    ext x
    simp only [zeroRadiusCenters, mem_image, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨y, hy, _⟩
    exact hρ.ne' hy
  rw [hz, measure_empty, add_zero]
  let : Finite (PositiveRadiusCenter ({p} : Set X) (fun _ => ρ)) := inferInstance
  have : Fintype (PositiveRadiusCenter ({p} : Set X) (fun _ => ρ)) := Fintype.ofFinite _
  rw [tsum_fintype]
  exact ENNReal.sum_lt_top.mpr (fun _ _ => by finiteness)

omit [ProperSpace X] in
/-- In a saturated ambient ball, its containment condition does not supply an
upper test scale. Finite singleton packing cannot satisfy the proposed lower
bound at every permitted radius in positive dimension. -/
theorem neckPackingMeasure_not_unbounded_lowerBound {k : ℕ} (hk : 0 < k)
    (p : X) {ρ : ℝ≥0} (hρ : 0 < ρ) (hball : ball p 2 = univ)
    {A : ℝ} (hA : 0 < A) :
    ¬ ∀ r : ℝ, 0 < r → (ρ : ℝ) ≤ r → ball p (2 * r) ⊆ ball p 2 →
      ENNReal.ofReal (A⁻¹ * r ^ k) ≤ neckPackingMeasure k {p} (fun _ => ρ) (ball p r) := by
  intro h
  apply not_ball_power_lowerBound_of_finite (neckPackingMeasure k {p} (fun _ => ρ))
    (ne_top_of_lt (neckPackingMeasure_singleton_lt_top k p hρ)) p hk (inv_pos.mpr hA) ρ
  intro r hr hρr
  apply h r hr hρr
  rw [hball]
  exact subset_univ _
end CheegerJiangNaber
