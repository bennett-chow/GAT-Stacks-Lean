/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.QuantitativeStratification.ConeSplitting
/-!
# Quantitative cone splitting from regularized energy pinching

The [4,5] energy drop controls radial symmetry on B₄ at every selected center.
The centers lie in B₁(0), while the output ball is centered at the possibly
nonzero base center. Their mutual distances are bounded by two, and B₁ at the
base lies in every B₄ used in the comparison.

Source: Chow--Jiang--Naber, `Chapter4.tex`, `t:quant_cone_splitting_stationary`
and `eq 4.66 04242025`, snapshot `received-2026-10-23`.
-/
open MeasureTheory Set
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

private def fourFivePinchingConstant (d : ℕ) : ℝ :=
  (d : ℝ) / (4 * ((4 : ℝ) ^ (-(d : ℝ)) - (5 : ℝ) ^ (-(d : ℝ))) *
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 4))

private theorem fourFivePinchingConstant_pos {d : ℕ} (hd : 0 < d) :
    0 < fourFivePinchingConstant d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hp : (5 : ℝ) ^ (-(d : ℝ)) < (4 : ℝ) ^ (-(d : ℝ)) :=
    Real.rpow_lt_rpow_of_neg (by norm_num) (by norm_num) (neg_neg_of_pos hd')
  have hV : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 4) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 (by norm_num : (0 : ℝ) < 4)).ne'
      (measure_ball_lt_top (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))).ne
  unfold fourFivePinchingConstant
  exact div_pos hd' (mul_pos (mul_pos (by norm_num) (sub_pos.mpr hp)) hV)

private theorem IsDomainStationary.zero_symmetry_of_four_five_drop
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hd : 0 < d) (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (a : E) (hball : Metric.ball a 5 ⊆ Ω) {ε : ℝ}
    (hdrop : regularizedDirichletEnergy hu a 5 - regularizedDirichletEnergy hu a 4 < ε) :
    IsQuantitativelySymmetric hu 0 (fourFivePinchingConstant d * ε) a 4 := by
  rw [isQuantitativelySymmetric_zero_iff]
  refine ⟨by norm_num, (Metric.ball_subset_ball (by norm_num : (4 : ℝ) ≤ 5)).trans hball, ?_⟩
  have hh := h.radial_average_le_regularizedDirichletEnergy_sub hd hΩ hΩb a
    (by norm_num : (0 : ℝ) < 4) (by norm_num : (4 : ℝ) < 5) hball
  rw [Measure.addHaar_real_ball_center] at hh
  exact hh.trans_lt (mul_lt_mul_of_pos_left hdrop (fourFivePinchingConstant_pos hd))

/-- An explicit uniform constant for cone splitting from the [4,5] energy drop. -/
def stationaryConeSplittingConstant (d : ℕ) (τ : ℝ) : ℝ :=
  coneSplittingConstant d τ 2 4 * fourFivePinchingConstant d

theorem stationaryConeSplittingConstant_pos {d : ℕ} (hd : 0 < d) (τ : ℝ) :
    0 < stationaryConeSplittingConstant d τ :=
  mul_pos (coneSplittingConstant_pos d τ 2 (by norm_num)) (fourFivePinchingConstant_pos hd)

/-- Regularized pinching at separated centers forces symmetry at the actual base center. -/
theorem IsDomainStationary.cone_splitting_of_energyDrop
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hd : 0 < d) (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (hball : Metric.ball (0 : E) 6 ⊆ Ω) {k : ℕ} (a : E) (b : Fin k → E)
    {τ ε : ℝ} (hτ : 0 < τ) (ha : a ∈ Metric.ball 0 1)
    (hb : ∀ i, b i ∈ Metric.ball 0 1)
    (hsep : ∀ i, τ ≤ Metric.infDist (b i - a)
      (Submodule.span ℝ ((fun j => b j - a) '' Set.Iio i) : Set E))
    (hbase : regularizedDirichletEnergy hu a 5 - regularizedDirichletEnergy hu a 4 < ε)
    (hcenters : ∀ i, regularizedDirichletEnergy hu (b i) 5 -
      regularizedDirichletEnergy hu (b i) 4 < ε) :
    IsQuantitativelySymmetric hu k (stationaryConeSplittingConstant d τ * ε) a 1 := by
  have hcontain (c : E) (hc : c ∈ Metric.ball 0 1) : Metric.ball c 5 ⊆ Ω := by
    apply (Metric.ball_subset_ball' ?_).trans hball
    have hh := Metric.mem_ball.mp hc
    linarith
  have hsym := h.zero_symmetry_of_four_five_drop hd hΩ hΩb a (hcontain a ha) hbase
  have hsymi (i : Fin k) := h.zero_symmetry_of_four_five_drop hd hΩ hΩb (b i)
    (hcontain (b i) (hb i)) (hcenters i)
  have hnorm (i : Fin k) : ‖b i - a‖ ≤ 2 := by
    have ha' : ‖a‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using ha
    have hb' : ‖b i‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hb i
    exact (norm_sub_le _ _).trans (by linarith)
  have hh := hsym.cone_splitting hΩb a b hτ (by norm_num : (0 : ℝ) ≤ 2)
    (by norm_num : (1 + 2 : ℝ) ≤ 4) hnorm hsep hsymi
  simpa only [stationaryConeSplittingConstant, mul_assoc] using hh
end DeGiorgi
