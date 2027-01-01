/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Topology.MetricSpace.SeparatedCover
import Mathlib.Analysis.Normed.Module.FiniteDimension

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Uniform packing bounds under translation and scaling

For a fixed radius ratio and separation ratio in a finite-dimensional normed
space, the number of separated centers is uniformly bounded. The bound is
obtained from compactness of one fixed ball and is independent of center,
positive scale, and finite family. The final Haar comparison also supplies the
explicit variable-ratio polynomial bound. Its volume-cancellation argument
follows Mathlib's MIT-licensed `Besicovitch.card_le_of_separated`, with arbitrary
positive separation and nonnegative radius; dependency notices are preserved.
-/
open Set Metric
open scoped NNReal ENNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A fixed radius/separation ratio gives a uniform finite packing bound. -/
theorem exists_card_bound_separated_closedBall (R : ℝ) {δ : ℝ≥0} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ (a : E) (r : ℝ), 0 < r → ∀ s : Finset E,
      (∀ x ∈ s, dist x a ≤ R * r) →
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → (δ : ℝ) * r < dist x y) → s.card ≤ N := by
  classical
  have hp := Metric.packingNumber_ne_top_of_totallyBounded hδ
    (isCompact_closedBall (0 : E) R).totallyBounded
  refine ⟨(packingNumber δ (closedBall (0 : E) R)).toNat, ?_⟩
  intro a r hr s hball hsep
  let T : E → E := fun x => r⁻¹ • (x - a)
  have hTi : Function.Injective T := by
    intro x y hxy
    have h := congrArg (fun z : E => r • z) hxy
    have heq : x - a = y - a := by
      simpa only [T, smul_smul, mul_inv_cancel₀ hr.ne', one_smul] using h
    exact sub_left_injective heq
  let t := s.image T
  have hsub : (t : Set E) ⊆ closedBall (0 : E) R := by
    rintro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    rw [mem_closedBall, dist_zero_right]
    change ‖r⁻¹ • (x - a)‖ ≤ R
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    apply (inv_mul_le_iff₀ hr).mpr
    simpa only [dist_eq_norm, mul_comm] using hball x hx
  have hTdist (x y : E) : dist (T x) (T y) = r⁻¹ * dist x y := by
    rw [dist_eq_norm, dist_eq_norm]
    change ‖r⁻¹ • (x - a) - r⁻¹ • (y - a)‖ = _
    rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
  have ht : IsSeparated δ (t : Set E) := by
    intro z hz w hw hzw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
    have hxy : x ≠ y := fun h => hzw (congrArg T h)
    have hd : (δ : ℝ) < dist (T x) (T y) := by
      rw [hTdist]
      apply (lt_inv_mul_iff₀ hr).mpr
      simpa only [mul_comm] using hsep x hx y hy hxy
    rw [edist_nndist]
    exact ENNReal.coe_lt_coe.mpr (NNReal.coe_lt_coe.mp hd)
  have hcard := ht.encard_le_packingNumber hsub
  have hnat := ENat.toNat_le_toNat hcard hp
  simpa only [Set.encard_coe_eq_coe_finsetCard, ENat.toNat_natCast,
    t, Finset.card_image_of_injective s hTi] using hnat

/-- Bounded sets admit finite covers with separated centers and a uniform
multiplicity bound for their fourfold balls. The centers remain in the set. -/
theorem exists_finite_separated_cover_bounded_overlap :
    ∃ N : ℕ, ∀ (A : Set E), TotallyBounded A → ∀ (r : ℝ), 0 < r →
      ∃ s : Finset E, (∀ a ∈ s, a ∈ A) ∧
        (∀ x ∈ A, ∃ a ∈ s, dist x a ≤ r / 5) ∧
        (∀ a ∈ s, ∀ b ∈ s, a ≠ b → r / 5 < dist a b) ∧
        ∀ x : E, (s.filter (fun a => dist a x ≤ 4 * r)).card ≤ N := by
  classical
  obtain ⟨N, hN⟩ := exists_card_bound_separated_closedBall (E := E) 4
    (δ := (1 / 5 : ℝ≥0)) (by norm_num)
  refine ⟨N, ?_⟩
  intro A hA r hr
  let ε : ℝ≥0 := ⟨r / 5, by positivity⟩
  obtain ⟨C, hCA, hC, hsep, hcover⟩ :=
    Metric.exists_finite_separated_cover_of_totallyBounded
      (ε := ε) (by change 0 < r / 5; positivity) hA
  let s := Set.Finite.toFinset hC
  have hs (x : E) : x ∈ s ↔ x ∈ C := Set.Finite.mem_toFinset hC
  have hssep (a : E) (ha : a ∈ s) (b : E) (hb : b ∈ s) (hab : a ≠ b) :
      r / 5 < dist a b := by
    have h := hsep (hs a |>.mp ha) (hs b |>.mp hb) hab
    change (ε : ℝ≥0∞) < edist a b at h
    rw [edist_nndist] at h
    exact NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp h)
  refine ⟨s, (fun a ha => hCA (hs a |>.mp ha)), ?_, hssep, ?_⟩
  · intro x hx
    obtain ⟨a, ha, hdist⟩ := hcover hx
    refine ⟨a, hs a |>.mpr ha, ?_⟩
    change edist x a ≤ (ε : ℝ≥0∞) at hdist
    rw [edist_nndist] at hdist
    exact NNReal.coe_le_coe.mpr (ENNReal.coe_le_coe.mp hdist)
  · intro x
    apply hN x r hr
    · intro a ha
      exact (Finset.mem_filter.mp ha).2
    · intro a ha b hb hab
      have h := hssep a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hab
      norm_num only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
      convert h using 1
      ring

end

open Set Metric MeasureTheory Module
open scoped ENNReal NNReal
noncomputable section

namespace Finset
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Finite separated centers in a ball obey the dimension-dependent Haar
packing bound, at every positive separation and nonnegative radius. -/
theorem card_le_pow_of_separated_closedBall (S : Finset E) (a : E)
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ)
    (hball : ∀ x ∈ S, dist x a ≤ R)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ dist x y) :
    (S.card : ℝ) ≤ (1 + 2 * R / δ) ^ finrank ℝ E := by
  classical
  borelize E
  let μ : Measure E := Measure.addHaar
  have hhalf : 0 < δ / 2 := by positivity
  have houter : 0 < R + δ / 2 := by positivity
  have hdisj : (S : Set E).PairwiseDisjoint (fun x => ball x (δ / 2)) := by
    intro x hx y hy hxy
    apply ball_disjoint_ball
    have hh := hsep x hx y hy hxy
    linarith only [hh]
  have hsub : (⋃ x ∈ S, ball x (δ / 2)) ⊆ ball a (R + δ / 2) := by
    refine iUnion₂_subset fun x hx => ?_
    apply ball_subset_ball'
    have hh := hball x hx
    linarith only [hh]
  have hmass :
      (S.card : ℝ≥0∞) * ENNReal.ofReal ((δ / 2) ^ finrank ℝ E) * μ (ball 0 1) ≤
        ENNReal.ofReal ((R + δ / 2) ^ finrank ℝ E) * μ (ball 0 1) := by
    calc
      (S.card : ℝ≥0∞) * ENNReal.ofReal ((δ / 2) ^ finrank ℝ E) * μ (ball 0 1) =
          μ (⋃ x ∈ S, ball x (δ / 2)) := by
        rw [measure_biUnion_finset hdisj fun _ _ => measurableSet_ball]
        simp only [μ.addHaar_ball_of_pos _ hhalf, Finset.sum_const,
          nsmul_eq_mul, mul_assoc]
      _ ≤ μ (ball a (R + δ / 2)) := measure_mono hsub
      _ = ENNReal.ofReal ((R + δ / 2) ^ finrank ℝ E) * μ (ball 0 1) :=
        μ.addHaar_ball_of_pos a houter
  have hcancel : (S.card : ℝ≥0∞) * ENNReal.ofReal ((δ / 2) ^ finrank ℝ E) ≤
      ENNReal.ofReal ((R + δ / 2) ^ finrank ℝ E) :=
    (ENNReal.mul_le_mul_iff_left (measure_ball_pos μ 0 zero_lt_one).ne'
      measure_ball_lt_top.ne).mp hmass
  have hreal : (S.card : ℝ) * (δ / 2) ^ finrank ℝ E ≤
      (R + δ / 2) ^ finrank ℝ E := by
    have hh := ENNReal.toReal_le_of_le_ofReal (pow_nonneg houter.le _) hcancel
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (pow_nonneg hhalf.le _)] using hh
  have hratio : (R + δ / 2) / (δ / 2) = 1 + 2 * R / δ := by
    field_simp [hδ.ne']
    ring
  calc
    (S.card : ℝ) ≤ (R + δ / 2) ^ finrank ℝ E / (δ / 2) ^ finrank ℝ E :=
      (le_div_iff₀ (pow_pos hhalf _)).mpr hreal
    _ = ((R + δ / 2) / (δ / 2)) ^ finrank ℝ E := (div_pow _ _ _).symm
    _ = (1 + 2 * R / δ) ^ finrank ℝ E := by rw [hratio]

end Finset
