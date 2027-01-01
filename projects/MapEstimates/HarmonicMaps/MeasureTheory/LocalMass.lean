/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Topology.MetricSpace.SeparatedCover
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

import HarmonicMaps.Analysis.Normed.UniformPacking

/-!
# Uniform finite local-to-total mass

An ambient packing number is chosen before the measure, subset and ball
bound. Internal centers stay in the covered subset. No measurability of
that subset or global finite-mass hypothesis is required.
-/

open Set Metric MeasureTheory
open scoped NNReal ENNReal
noncomputable section

/-- A totally bounded ambient set admits a uniform finite local-to-total mass
bound. The constant is independent of the measure and of the covered subset;
the ball bound is required only at centers belonging to that subset. -/
theorem TotallyBounded.exists_nat_measure_le_of_ball
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {A : Set X} (hA : TotallyBounded A) {r : ℝ} (hr : 0 < r) :
    ∃ N : ℕ, ∀ (μ : Measure X) (S : Set X), S ⊆ A → ∀ B : ℝ≥0∞,
      (∀ y ∈ S, μ (ball y r) ≤ B) → μ S ≤ (N : ℝ≥0∞) * B := by
  classical
  let ε : ℝ≥0 := ⟨r / 2, by positivity⟩
  have hε : 0 < ε := by
    change 0 < r / 2
    positivity
  have hp : packingNumber ε A ≠ ⊤ :=
    packingNumber_ne_top_of_totallyBounded hε hA
  refine ⟨(packingNumber ε A).toNat, ?_⟩
  intro μ S hSA B hball
  obtain ⟨C, hCS, hfin, hsep, hcover⟩ :=
    exists_finite_separated_cover_of_totallyBounded hε (hA.subset hSA)
  have hcard : hfin.toFinset.card ≤ (packingNumber ε A).toNat := by
    have hcard' := hsep.encard_le_packingNumber (hCS.trans hSA)
    rw [hfin.encard_eq_coe_toFinset_card] at hcard'
    simpa only [ENat.toNat_natCast] using ENat.toNat_le_toNat hcard' hp
  have hcovered : S ⊆ ⋃ c ∈ hfin.toFinset, ball c r := by
    intro x hx
    obtain ⟨c, hc, hxc⟩ := hcover hx
    have hd : dist x c ≤ (ε : ℝ) := by
      change edist x c ≤ (ε : ℝ≥0∞) at hxc
      rw [edist_nndist] at hxc
      exact NNReal.coe_le_coe.mpr (ENNReal.coe_le_coe.mp hxc)
    refine mem_iUnion.mpr ⟨c, mem_iUnion.mpr ⟨hfin.mem_toFinset.mpr hc, ?_⟩⟩
    change dist x c < r
    exact hd.trans_lt (by change r / 2 < r; linarith)
  calc
    μ S ≤ μ (⋃ c ∈ hfin.toFinset, ball c r) := measure_mono hcovered
    _ ≤ ∑ c ∈ hfin.toFinset, μ (ball c r) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _c ∈ hfin.toFinset, B := by
      apply Finset.sum_le_sum
      intro c hc
      exact hball c (hCS (hfin.mem_toFinset.mp hc))
    _ = (hfin.toFinset.card : ℝ≥0∞) * B := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((packingNumber ε A).toNat : ℝ≥0∞) * B := by
      apply mul_le_mul_left
      exact_mod_cast hcard

/-!
# Explicit internal-net extension of local ball mass

The centers belong to the actual subset being covered. A finite separated net
and the existing dimension-dependent Haar packing bound give a quantitative
local-to-total estimate. Neither subset measurability nor finite or SFinite
measure is assumed. The scaled corollary works for every positive θ; the
intended interior application further restricts θ≤1.
-/

open Set Metric MeasureTheory Module
open scoped NNReal ENNReal
noncomputable section
namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E]

/-- Internal small-ball mass bounds extend to an arbitrary subset of an ambient
ball. Both radii are explicit; only the ambient radius may be zero. -/
theorem measure_inter_ball_le_of_internal_ball_bound
    (μ : Measure E) (S : Set E) (x : E) {t r : ℝ}
    (ht : 0 ≤ t) (hr : 0 < r) (B : ℝ≥0∞)
    (hball : ∀ y ∈ S ∩ ball x t, μ (ball y r) ≤ B) :
    μ (S ∩ ball x t) ≤
      ENNReal.ofReal ((1 + 4 * t / r) ^ finrank ℝ E) * B := by
  classical
  let ε : ℝ≥0 := ⟨r / 2, by positivity⟩
  have hε : 0 < ε := by change 0 < r / 2; positivity
  have htotal : TotallyBounded (S ∩ ball x t) :=
    (isCompact_closedBall x t).totallyBounded.subset
      (fun _ hy => ball_subset_closedBall hy.2)
  obtain ⟨C, hCS, hfin, hsep, hcover⟩ :=
    exists_finite_separated_cover_of_totallyBounded hε htotal
  let s := hfin.toFinset
  have hmem (y : E) : y ∈ s ↔ y ∈ C := hfin.mem_toFinset
  have hsball : ∀ y ∈ s, dist y x ≤ t := by
    intro y hy
    exact (hCS ((hmem y).mp hy)).2.le
  have hssep : ∀ y ∈ s, ∀ z ∈ s, y ≠ z → r / 2 ≤ dist y z := by
    intro y hy z hz hyz
    have hh := hsep ((hmem y).mp hy) ((hmem z).mp hz) hyz
    change (ε : ℝ≥0∞) < edist y z at hh
    rw [edist_nndist] at hh
    have hd : (ε : ℝ) < dist y z :=
      NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp hh)
    exact hd.le
  have hratio : 1 + 2 * t / (r / 2) = 1 + 4 * t / r := by
    field_simp [hr.ne']
    ring
  have hcardReal : (s.card : ℝ) ≤ (1 + 4 * t / r) ^ finrank ℝ E := by
    have hh := s.card_le_pow_of_separated_closedBall x ht
      (by positivity : 0 < r / 2) hsball hssep
    simpa only [hratio] using hh
  have hcard : (s.card : ℝ≥0∞) ≤
      ENNReal.ofReal ((1 + 4 * t / r) ^ finrank ℝ E) := by
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hcardReal
  have hcovered : S ∩ ball x t ⊆ ⋃ y ∈ s, ball y r := by
    intro z hz
    obtain ⟨y, hy, hzy⟩ := hcover hz
    have hd : dist z y ≤ (ε : ℝ) := by
      change edist z y ≤ (ε : ℝ≥0∞) at hzy
      rw [edist_nndist] at hzy
      exact NNReal.coe_le_coe.mpr (ENNReal.coe_le_coe.mp hzy)
    refine mem_iUnion.mpr ⟨y, mem_iUnion.mpr ⟨(hmem y).mpr hy, ?_⟩⟩
    change dist z y < r
    exact hd.trans_lt (by change r / 2 < r; linarith only [hr])
  calc
    μ (S ∩ ball x t) ≤ μ (⋃ y ∈ s, ball y r) := measure_mono hcovered
    _ ≤ ∑ y ∈ s, μ (ball y r) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _y ∈ s, B := by
      apply Finset.sum_le_sum
      intro y hy
      exact hball y (hCS ((hmem y).mp hy))
    _ = (s.card : ℝ≥0∞) * B := by simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul' hcard le_rfl

/-- Scale-explicit specialization for interior small balls. The result needs
only θ>0, so in particular it applies throughout the intended range 0<θ≤1. -/
theorem measure_inter_ball_le_of_internal_scaled_ball_bound
    (μ : Measure E) (S : Set E) (x : E) (k : ℕ) {t θ : ℝ}
    (ht : 0 < t) (hθ : 0 < θ) (C : ℝ≥0∞)
    (hball : ∀ y ∈ S ∩ ball x t,
      μ (ball y (θ * t / 2)) ≤ C * ENNReal.ofReal (t ^ k)) :
    μ (S ∩ ball x t) ≤
      ENNReal.ofReal ((1 + 8 / θ) ^ finrank ℝ E) * C * ENNReal.ofReal (t ^ k) := by
  have hratio : 1 + 4 * t / (θ * t / 2) = 1 + 8 / θ := by
    field_simp [hθ.ne', ht.ne']
    ring
  have hh := measure_inter_ball_le_of_internal_ball_bound μ S x ht.le
    (by positivity : 0 < θ * t / 2) (C * ENNReal.ofReal (t ^ k)) hball
  simpa only [hratio, mul_assoc] using hh

end MeasureTheory
end

/-!
# Extending boundary-admissible mass bounds

A measure
carried on an arbitrary set S is controlled on an interior ball whose center
need not belong to S. Internal covering centers have a genuine boundary margin.
No measurability of S, finite measure, or desired ball-mass bound is assumed.

-/

open Set Metric MeasureTheory Module
open scoped NNReal ENNReal
noncomputable section
namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E]

/-- Boundary-admissible bounds at carrier centers imply an explicit mass bound
on any interior ball with a four-radius margin, including off-carrier centers. -/
theorem measure_ball_le_of_boundary_admissible_bound
    (μ : Measure E) (S : Set E) (hcarried : μ Sᶜ = 0)
    (k : ℕ) (C : ℝ≥0∞) {b θ t : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (x : E) (ht : 0 < t) (hmargin : 4 * t ≤ b - ‖x‖)
    (hgood : ∀ y ∈ S, ‖y‖ < b → ∀ r : ℝ, 0 < r → r ≤ θ * (b - ‖y‖) →
      μ (ball y r) ≤ C * ENNReal.ofReal (r ^ k)) :
    μ (ball x t) ≤
      ENNReal.ofReal ((1 + 8 / θ) ^ finrank ℝ E) * C * ENNReal.ofReal (t ^ k) := by
  classical
  have hsub : ball x t ⊆ (S ∩ ball x t) ∪ Sᶜ := by
    intro y hy
    by_cases hys : y ∈ S
    · exact Or.inl ⟨hys, hy⟩
    · exact Or.inr hys
  have hcarried_ball : μ (ball x t) ≤ μ (S ∩ ball x t) := by
    calc
      μ (ball x t) ≤ μ ((S ∩ ball x t) ∪ Sᶜ) := measure_mono hsub
      _ ≤ μ (S ∩ ball x t) + μ Sᶜ := measure_union_le _ _
      _ = μ (S ∩ ball x t) := by rw [hcarried, add_zero]
  have hsmall : ∀ y ∈ S ∩ ball x t,
      μ (ball y (θ * t / 2)) ≤ C * ENNReal.ofReal (t ^ k) := by
    intro y hy
    have hdist : dist y x < t := hy.2
    have htriangle : ‖y‖ ≤ dist y x + ‖x‖ := by
      simpa only [dist_zero_right] using dist_triangle y x (0 : E)
    have hyb : ‖y‖ < b := by linarith only [htriangle, hdist, hmargin, ht]
    have hinner : t / 2 ≤ b - ‖y‖ := by
      linarith only [htriangle, hdist, hmargin, ht]
    have hrbound : θ * t / 2 ≤ θ * (b - ‖y‖) := by
      simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hinner hθ.le
    have hr : 0 < θ * t / 2 := by positivity
    have hrt : θ * t / 2 ≤ t := by
      have hh := mul_le_mul_of_nonneg_right hθ1 ht.le
      linarith only [hh, ht]
    exact (hgood y hy.1 hyb (θ * t / 2) hr hrbound).trans
      (mul_le_mul' le_rfl
        (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hr.le hrt k)))
  exact hcarried_ball.trans
    (measure_inter_ball_le_of_internal_scaled_ball_bound μ S x k ht hθ C hsmall)

end MeasureTheory

end
