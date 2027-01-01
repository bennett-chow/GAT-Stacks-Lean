/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Kernel.EuclideanEquation
import RicciFlow.Analysis.Calculus.LogarithmicCutoff
import RicciFlow.Analysis.Parabolic.HeatOperator

/-!
# Scalar terminal-spike functions and actual PDE inequalities

ER-MODEL-zero-initial-entropy: scalar PDE data only. No assertion about
canonical Ricci-flow kernel entropies or heat-kernel existence.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis.Parabolic.TerminalSpike
open Real.LogarithmicCutoff
open DifferentialGeometry.Analysis.Parabolic.Euclidean Laplacian InnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V]

/-- Scalar diagnostic only; this is not a Ricci - flow entropy. -/
def spike (Z : ℝ) (c : V) (t : ℝ) (x : V) : ℝ :=
  ((Module.finrank ℝ V : ℝ) / 2 * amplitude Z t) * shiftedGaussian c t x

/-- The explicit scalar source for the terminal - spike diagnostic. -/
def source (Z : ℝ) (c : V) (t : ℝ) (x : V) : ℝ :=
  (Module.finrank ℝ V : ℝ) / (2 * t) * activation Z t * shiftedGaussian c t x

omit [FiniteDimensional ℝ V] [Nontrivial V] in
/-- The scalar diagnostic is jointly smooth on a neighborhood of the closed time slab. -/
theorem spike_smooth (Z : ℝ) (c : V) :
    ContDiffOn ℝ ∞ (fun p : ℝ × V => spike Z c p.1 p.2) {p | -1 < p.1} :=
  (contDiffOn_const.mul ((amplitude_contDiff Z).comp contDiff_fst).contDiffOn).mul
    (shiftedGaussian_contDiffOn c)

omit [FiniteDimensional ℝ V] [Nontrivial V] in
/-- The scalar diagnostic has zero initial data. -/
theorem spike_initial (Z : ℝ) (c x : V) : spike Z c 0 x = 0 := by
  simp [spike, amplitude_zero]

omit [FiniteDimensional ℝ V] [Nontrivial V] in
/-- The normalized scalar diagnostic is nonnegative on the closed time slab. -/
theorem spike_nonneg {Z t : ℝ} (hZ : Real.log 2 < Z) (ht : t ∈ Set.Icc 0 1) (c x : V) :
    0 ≤ spike Z c t x := by
  exact mul_nonneg (mul_nonneg (by positivity) (amplitude_bounds hZ ht).1)
    (shiftedGaussian_pos c (by linarith [ht.1]) x).le

/-- The explicit source is the actual heat operator of the scalar diagnostic. -/
theorem spike_heatOperator (Z : ℝ) (c : V) {t : ℝ} (ht : 0 < t) (x : V) :
    heatOperator (spike Z c) t x = source Z c t x := by
  have h := heatOperator_time_mul
    ((amplitude_hasDerivAt Z ht.ne').const_mul ((Module.finrank ℝ V : ℝ) / 2))
    (shiftedGaussian_hasDerivAt c (by linarith))
    ((shiftedGaussian_spatial_contDiff c (by linarith)).of_le (by norm_num)) x
  change heatOperator (spike Z c) t x = _ at h
  rw [h]
  unfold source
  ring

omit [FiniteDimensional ℝ V] [Nontrivial V] in
/-- The explicit source satisfies both Nash trace bounds. -/
theorem source_bounds (Z : ℝ) (c : V) {t : ℝ} (ht : 0 < t) (x : V) :
    0 ≤ source Z c t x ∧ source Z c t x ≤ (Module.finrank ℝ V : ℝ) / (2 * t) := by
  obtain ⟨hα0, hα1⟩ := activation_bounds Z t
  have hG0 : 0 ≤ shiftedGaussian c t x := (shiftedGaussian_pos c (by linarith) x).le
  have hG1 := shiftedGaussian_le_one c ht.le x
  unfold source
  constructor
  · positivity
  · calc
      (Module.finrank ℝ V : ℝ) / (2 * t) * activation Z t * shiftedGaussian c t x ≤
          (Module.finrank ℝ V : ℝ) / (2 * t) * activation Z t := by
            exact (mul_le_mul_of_nonneg_left hG1 (by positivity)).trans_eq (mul_one _)
      _ ≤ (Module.finrank ℝ V : ℝ) / (2 * t) := by
        exact (mul_le_mul_of_nonneg_left hα1 (by positivity)).trans_eq (mul_one _)

/-- The explicit source satisfies the scalar Nash square inequality. -/
theorem source_square_inequality (Z : ℝ) (c : V) {t : ℝ} (ht : 0 < t) (x : V) :
    2 / (Module.finrank ℝ V : ℝ) * t ^ 2 * source Z c t x ^ 2 ≤
      heatOperator (fun s y => s ^ 2 * source Z c s y) t x := by
  have heq : (fun s y => s ^ 2 * source Z c s y) =
      fun s y => ((Module.finrank ℝ V : ℝ) / 2 * (s * activation Z s)) *
        shiftedGaussian c s y := by
    funext s y
    unfold source
    by_cases hs : s = 0
    · simp [hs]
    · field_simp
  rw [heq]
  have hα' : HasDerivAt (activation Z) (deriv (activation Z) t) t :=
    ((activation_contDiff Z).differentiable (by norm_num) t).hasDerivAt
  have hbox := heatOperator_time_mul (((hasDerivAt_id t).fun_mul hα').const_mul
    ((Module.finrank ℝ V : ℝ) / 2)) (shiftedGaussian_hasDerivAt c (by linarith))
    ((shiftedGaussian_spatial_contDiff c (by linarith)).of_le (by norm_num)) x
  change heatOperator (fun s y => ((Module.finrank ℝ V : ℝ) / 2 *
    (s * activation Z s)) * shiftedGaussian c s y) t x = _ at hbox
  rw [hbox]
  have hn : 0 < (Module.finrank ℝ V : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  obtain ⟨hα0, hα1⟩ := activation_bounds Z t
  have hdα := activation_deriv_nonneg Z t
  have hG0 : 0 ≤ shiftedGaussian c t x := (shiftedGaussian_pos c (by linarith) x).le
  have hG1 := shiftedGaussian_le_one c ht.le x
  have hb0 : 0 ≤ activation Z t * shiftedGaussian c t x := mul_nonneg hα0 hG0
  have hb1 : activation Z t * shiftedGaussian c t x ≤ 1 :=
    (mul_le_mul_of_nonneg_left hG1 hα0).trans (by simpa using hα1)
  have hb2 := mul_self_le_mul_self hb0 hb1
  have hb : (activation Z t * shiftedGaussian c t x) ^ 2 ≤
      activation Z t * shiftedGaussian c t x := by nlinarith
  have hterm : 0 ≤ t * deriv (activation Z) t * shiftedGaussian c t x := by positivity
  unfold source
  field_simp
  dsimp only [id]
  nlinarith

/-- Both trace bounds and the square inequality hold for the actual heat operator. -/
theorem spike_nash_inequalities (Z : ℝ) (c : V) {t : ℝ} (ht : 0 < t) (x : V) :
    0 ≤ heatOperator (spike Z c) t x ∧
    heatOperator (spike Z c) t x ≤ (Module.finrank ℝ V : ℝ) / (2 * t) ∧
    2 / (Module.finrank ℝ V : ℝ) * t ^ 2 * (heatOperator (spike Z c) t x) ^ 2 ≤
      heatOperator (fun s y => s ^ 2 * heatOperator (spike Z c) s y) t x := by
  have heq : (fun s y => s ^ 2 * heatOperator (spike Z c) s y) =ᶠ[𝓝 t]
      (fun s y => s ^ 2 * source Z c s y) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    funext y
    rw [spike_heatOperator Z c hs]
  rw [heatOperator_congr_time heq x, spike_heatOperator Z c ht]
  exact ⟨(source_bounds Z c ht x).1, (source_bounds Z c ht x).2,
    source_square_inequality Z c ht x⟩


end DifferentialGeometry.Analysis.Parabolic.TerminalSpike
