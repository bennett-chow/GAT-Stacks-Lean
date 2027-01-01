/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.TerminalSpike.Core
import RicciFlow.Analysis.Heat.Kernel.GaussianRatios
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Normalization and locally uniform decay of scalar terminal spikes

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
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open Set Filter
open scoped Topology
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V]

/-- The amplitude needed to make the scalar terminal spike exactly one. -/
def normalization (e : V) (a L : ℝ) : ℝ :=
  2 / ((Module.finrank ℝ V : ℝ) * shiftedGaussian (L • e) 1 (a • e))

/-- The required normalization diverges as the center escapes. -/
theorem normalization_tendsto {e : V} (he : ‖e‖ = 1) (a : ℝ) :
    Tendsto (normalization e a) atTop atTop := by
  have hn : 0 < (Module.finrank ℝ V : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hG : Tendsto (fun L : ℝ => shiftedGaussian (L • e) 1 (a • e)) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨shiftedGaussian_target_tendsto he a,
      Eventually.of_forall (fun L => shiftedGaussian_pos _ (by norm_num) _)⟩
  have hi := tendsto_inv_nhdsGT_zero.comp hG
  convert hi.const_mul_atTop (div_pos (by norm_num : (0:ℝ)<2) hn) using 1
  funext L
  simp only [normalization, Function.comp_apply]
  ring

/-- The normalized scalar diagnostic is exactly one at the displaced terminal point. -/
theorem spike_terminal {e : V} {a L : ℝ}
    (hZ : Real.log 2 < normalization e a L) :
    spike (normalization e a L) (L • e) 1 (a • e) = 1 := by
  rw [spike, amplitude_one hZ]
  unfold normalization
  have hn : (Module.finrank ℝ V : ℝ) ≠ 0 := (Nat.cast_pos.mpr Module.finrank_pos).ne'
  have hG := (shiftedGaussian_pos (L • e) (by norm_num : (-1:ℝ)<1) (a • e)).ne'
  field_simp

/-- The normalized scalar diagnostic is bounded by the actual Gaussian ratio. -/
theorem spike_normalized_bound {e : V} {a L t : ℝ}
    (hZ : Real.log 2 < normalization e a L) (ht : t ∈ Icc 0 1) (x : V) :
    spike (normalization e a L) (L • e) t x ≤
      shiftedGaussian (L • e) t x / shiftedGaussian (L • e) 1 (a • e) := by
  have hn : 0 < (Module.finrank ℝ V : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hG0 : 0 ≤ shiftedGaussian (L • e) t x :=
    (shiftedGaussian_pos (L • e) (by linarith [ht.1]) x).le
  have hG1 := (shiftedGaussian_pos (L • e) (by norm_num : (-1:ℝ)<1) (a • e)).ne'
  calc
    spike (normalization e a L) (L • e) t x ≤
        ((Module.finrank ℝ V : ℝ) / 2 * normalization e a L) * shiftedGaussian (L • e) t x := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (amplitude_bounds hZ ht).2 (by positivity)) hG0
    _ = shiftedGaussian (L • e) t x / shiftedGaussian (L • e) 1 (a • e) := by
      unfold normalization
      field_simp

/-- Exact normalized scalar value at the origin at the final time. -/
theorem spike_origin_eq {e : V} {a L : ℝ} (he : ‖e‖ = 1)
    (hZ : Real.log 2 < normalization e a L) :
    spike (normalization e a L) (L • e) 1 0 = Real.exp ((a ^ 2 - 2 * a * L) / 8) := by
  rw [← shiftedGaussian_ratio_origin he a L, spike, amplitude_one hZ]
  unfold normalization
  have hn : (Module.finrank ℝ V : ℝ) ≠ 0 := (Nat.cast_pos.mpr Module.finrank_pos).ne'
  have hG := (shiftedGaussian_pos (L • e) (by norm_num : (-1:ℝ)<1) (a • e)).ne'
  field_simp

/-- Uniform convergence to zero on every bounded strict - interior cylinder. -/
theorem spike_uniform_interior {e : V} (he : ‖e‖ = 1) (a : ℝ)
    {R T : ℝ} (hR : 0 ≤ R) (hT0 : 0 ≤ T) (hT1 : T < 1) :
    TendstoUniformlyOn (fun L : ℝ => fun p : ℝ × V =>
      spike (normalization e a L) (L • e) p.1 p.2) (fun _ => 0) atTop
      {p | p.1 ∈ Icc 0 T ∧ ‖p.2‖ ≤ R} := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hb := (gaussian_ratio_bound_tendsto (V := V) a R hT0 hT1).eventually_lt_const hε
  have hZ := (normalization_tendsto he a).eventually_gt_atTop (Real.log 2)
  filter_upwards [hb, hZ, eventually_ge_atTop R] with L hb hZ hLR
  intro p hp
  have ht : p.1 ∈ Icc 0 1 := ⟨hp.1.1, hp.1.2.trans hT1.le⟩
  rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (spike_nonneg hZ ht _ _)]
  exact ((spike_normalized_bound hZ ht p.2).trans
    (shiftedGaussian_ratio_bound he a hR hLR hp.1 hp.2)).trans_lt hb

/-- Locally uniform convergence to zero throughout the half - open time slab. -/
theorem spike_locallyUniform_interior {e : V} (he : ‖e‖ = 1) (a : ℝ) :
    TendstoLocallyUniformlyOn (fun L : ℝ => fun p : ℝ × V =>
      spike (normalization e a L) (L • e) p.1 p.2) (fun _ => 0) atTop
      {p | p.1 ∈ Ico 0 1} := by
  apply tendstoLocallyUniformlyOn_of_forall_exists_nhds
  intro p hp
  let T := (1 + p.1) / 2
  let R := ‖p.2‖+1
  refine ⟨{q : ℝ × V | q.1 ∈ Icc 0 T ∧ ‖q.2‖ ≤ R}, ?_,
    spike_uniform_interior he a (by dsimp [R]; positivity)
      (by dsimp [T]; linarith [hp.1]) (by dsimp [T]; linarith [hp.2])⟩
  have ht : {q : ℝ × V | q.1 < T} ∈ 𝓝 p :=
    (isOpen_lt continuous_fst continuous_const).mem_nhds (by dsimp [T]; linarith [hp.2])
  have hr : {q : ℝ × V | ‖q.2‖ < R} ∈ 𝓝 p :=
    (isOpen_lt continuous_snd.norm continuous_const).mem_nhds (by dsimp [R]; linarith)
  filter_upwards [mem_nhdsWithin_of_mem_nhds ht, mem_nhdsWithin_of_mem_nhds hr,
    self_mem_nhdsWithin] with q hqt hqr hqs
  exact ⟨⟨hqs.1, hqt.le⟩, hqr.le⟩

end DifferentialGeometry.Analysis.Parabolic.TerminalSpike
