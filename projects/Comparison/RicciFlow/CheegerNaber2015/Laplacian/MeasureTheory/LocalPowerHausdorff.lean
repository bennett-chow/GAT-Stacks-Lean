/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.MeasureTheory.LocalPowerPacking
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! Local power comparison implies finite Hausdorff measure on bounded balls
and the ambient Hausdorff-dimension bound. This is not a singular-set estimate. -/

noncomputable section
namespace MeasureTheory
open Set Filter Metric _root_.MeasureTheory.Measure
open scoped ENNReal NNReal Topology MeasureTheory
variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Canonical Hausdorff measure on every bounded ball is finite, with an
explicit constant obtained from finite separated covers. -/
theorem hausdorffMeasure_closedBall_le_of_local_power_comparison
    (μ : Measure X) [IsOpenPosMeasure μ] [IsFiniteMeasureOnCompacts μ] (d : ℕ) (K : ℝ → ℝ≥0)
    (hcomp : ∀ x : X, ∀ r s : ℝ, 0 < r → r ≤ s →
      μ (closedBall x s) ≤ (K s : ℝ≥0∞) * ENNReal.ofReal ((s / r) ^ d) * μ (closedBall x r))
    (p : X) {R : ℝ} (hR : 0 < R) :
    μH[(d : ℝ)] (closedBall p R) ≤ (K (2 * R) : ℝ≥0∞) ^ 2 * ENNReal.ofReal ((24 * R) ^ d) := by
  classical
  let r : ℕ → ℝ := fun k => R * (1 / ((k : ℝ) + 1))
  have hr (k : ℕ) : 0 < r k := by dsimp [r]; positivity
  have hrR (k : ℕ) : r k ≤ R := by
    dsimp [r]
    apply mul_le_of_le_one_right hR.le
    exact (div_le_one (by positivity)).mpr (by have := Nat.cast_nonneg (α := ℝ) k; linarith)
  have hrzero : Tendsto r atTop (𝓝 0) := by
    simpa [r] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => R) atTop (𝓝 R)).mul
      tendsto_one_div_add_atTop_nhds_zero_nat
  choose S hsub hsep hcover using fun k =>
    IsCompact.exists_finset_isSeparated_isCover (isCompact_closedBall p R)
      (r := NNReal.mk (r k) (hr k).le)
      (by intro h; exact (hr k).ne' (congrArg (fun a : ℝ≥0 => (a : ℝ)) h))
  let t : ∀ k : ℕ, (S k) → Set X := fun k i => closedBall (i : X) (r k)
  have hdiam (k : ℕ) (i : S k) : ediam (t k i) ≤ ENNReal.ofReal (2 * r k) := by
    apply ediam_le_of_forall_dist_le
    intro a ha b hb
    have ha' : dist a (i : X) ≤ r k := ha
    have hb' : dist (i : X) b ≤ r k := by
      change dist b (i : X) ≤ r k at hb
      rwa [dist_comm]
    exact (dist_triangle a (i : X) b).trans (by linarith)
  have hcov (k : ℕ) : closedBall p R ⊆ ⋃ i : S k, t k i := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := hcover k hx
    refine mem_iUnion.mpr ⟨⟨y, hy⟩, ?_⟩
    change dist x y ≤ r k
    change edist x y ≤ (NNReal.mk (r k) (hr k).le : ℝ≥0∞) at hxy
    rw [edist_dist, ← ENNReal.ofReal_eq_coe_nnreal (hr k).le] at hxy
    exact (ENNReal.ofReal_le_ofReal_iff (hr k).le).mp hxy
  have hsum (k : ℕ) : (∑ i : S k, ediam (t k i) ^ (d : ℝ)) ≤
      (K (2 * R) : ℝ≥0∞) ^ 2 * ENNReal.ofReal ((24 * R) ^ d) := by
    have hc := card_le_of_local_power_comparison μ d K hcomp p (hr k) (hrR k) (S k)
      (fun x hx => hsub k hx) (by
        intro x hx y hy hxy
        have hh := hsep k hx hy hxy
        have hdist : ENNReal.ofReal (r k) < edist x y := by
          simpa only [ENNReal.ofReal_eq_coe_nnreal (hr k).le] using hh
        rw [edist_dist] at hdist
        exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (hr k).le).mp hdist).le)
    calc
      _ ≤ ∑ _i : S k, ENNReal.ofReal (2 * r k) ^ d := by
        apply Finset.sum_le_sum
        intro i _
        rw [ENNReal.rpow_natCast]
        exact pow_le_pow_left' (hdiam k i) d
      _ = (S k).card * ENNReal.ofReal ((2 * r k) ^ d) := by
        simp [ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * r k)]
      _ ≤ ((K (2 * R) : ℝ≥0∞) ^ 2 * ENNReal.ofReal ((12 * R / r k) ^ d)) *
          ENNReal.ofReal ((2 * r k) ^ d) :=
        mul_le_mul' hc le_rfl
      _ = (K (2 * R) : ℝ≥0∞) ^ 2 * ENNReal.ofReal ((24 * R) ^ d) := by
        rw [mul_assoc]
        congr 1
        rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]
        congr 2
        field_simp [(hr k).ne']
        ring
  have hscale : Tendsto (fun k => ENNReal.ofReal (2 * r k)) atTop (𝓝 0) := by
    simpa only [mul_zero, ENNReal.ofReal_zero, Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto _).comp
        ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2)).mul hrzero)
  exact (hausdorffMeasure_le_liminf_sum (d : ℝ) (closedBall p R)
    (fun k => ENNReal.ofReal (2 * r k)) hscale t
    (Eventually.of_forall hdiam) (Eventually.of_forall hcov)).trans
      (liminf_le_of_frequently_le' (Eventually.of_forall hsum).frequently)
end MeasureTheory

namespace MeasureTheory
open Set Metric _root_.MeasureTheory.Measure
open scoped ENNReal NNReal MeasureTheory
variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]

/-- A proper full-support measure with local power comparison bounds the
canonical Hausdorff dimension of its whole metric space. -/
theorem dimH_univ_le_of_local_power_comparison
    (μ : Measure X) [IsOpenPosMeasure μ] [IsFiniteMeasureOnCompacts μ] (d : ℕ) (K : ℝ → ℝ≥0)
    (hcomp : ∀ x : X, ∀ r s : ℝ, 0 < r → r ≤ s →
      μ (closedBall x s) ≤ (K s : ℝ≥0∞) * ENNReal.ofReal ((s / r) ^ d) * μ (closedBall x r))
    (p : X) : dimH (univ : Set X) ≤ d := by
  rw [← iUnion_closedBall_nat p, dimH_iUnion]
  apply iSup_le
  intro k
  by_cases hk : k = 0
  · subst k
    simp
  have hkpos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hh := hausdorffMeasure_closedBall_le_of_local_power_comparison μ d K hcomp p hkpos
  have hfinite : μH[(d : ℝ)] (closedBall p (k : ℝ)) ≠ ∞ :=
    ne_of_lt (hh.trans_lt (by finiteness))
  exact_mod_cast dimH_le_of_hausdorffMeasure_ne_top (d := (d : ℝ≥0)) hfinite
end MeasureTheory
