/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.Holder.CompactConvergence
import DifferentialGeometry.Analysis.Schauder.Holder.Basic

/-! # Strong convergence at every lower Hölder exponent -/

noncomputable section
open Set Filter Metric
open scoped Topology NNReal ENNReal
namespace DifferentialGeometry.HarmonicRadius
open Analysis.Schauder

theorem tendsto_eHolderSeminormOn_sub_of_uniform {X F : Type*} [MetricSpace X]
    [NormedAddCommGroup F] {K : Set X} {f : ℕ → X → F} {g : X → F} {α β C : ℝ≥0}
    (hα : α < β) (hf : ∀ s, HolderOnWith C β (f s) K) (hc : TendstoUniformlyOn f g atTop K) :
    Tendsto (fun s => eHolderSeminormOn α K (f s - g)) atTop (𝓝 0) := by
  have hg := holderOnWith_of_tendsto (Eventually.of_forall hf) (fun _ hx => hc.tendsto_at hx)
  have hsub (s) : HolderOnWith (C + C) β (f s - g) K :=
    HolderWith.restrict_iff.mp (holderWith_sub (hf s).holderWith hg.holderWith)
  rw [ENNReal.tendsto_nhds_zero]
  intro b hb
  obtain ⟨ε, hε, hεb⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb
  have hε' : 0 < (ε : ℝ) := by exact_mod_cast ENNReal.coe_pos.mp hε
  have hab : 0 < (β : ℝ) - (α : ℝ) := sub_pos.mpr (by exact_mod_cast hα)
  have hlim : Tendsto (fun t : ℝ => ((C + C : ℝ≥0) : ℝ) * t ^ ((β : ℝ) - α))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, id_eq] using tendsto_const_nhds.mul
      ((tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero hab)
  obtain ⟨δ, hδ, hsmall⟩ :=
    (eventually_mem_nhdsWithin.and (hlim.eventually_lt_const hε')).exists
  change 0 < δ at hδ
  have hδa := Real.rpow_pos_of_pos hδ (α : ℝ)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hc
    ((ε : ℝ) * δ ^ (α : ℝ) / 2) (half_pos (mul_pos hε' hδa))] with s hs
  apply le_trans _ hεb.le
  apply HolderWith.eHolderNorm_le
  apply HolderOnWith.holderWith
  intro x hx y hy
  rw [edist_nndist, edist_nndist, ← ENNReal.coe_rpow_of_nonneg _ α.coe_nonneg,
    ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
  change dist ((f s - g) x) ((f s - g) y) ≤ (ε : ℝ) * (dist x y) ^ (α : ℝ)
  by_cases hd : dist x y ≤ δ
  · apply ((hsub s).dist_le hx hy).trans
    have heq : (dist x y) ^ (β : ℝ) =
        (dist x y) ^ ((β : ℝ) - α) * (dist x y) ^ (α : ℝ) := by
      rw [← Real.rpow_add_of_nonneg dist_nonneg hab.le α.coe_nonneg, sub_add_cancel]
    rw [heq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg hd hab.le) (C + C).coe_nonneg).trans hsmall.le)
      (Real.rpow_nonneg dist_nonneg _)
  · have hu (z : X) (hz : z ∈ K) : ‖(f s - g) z‖ < (ε : ℝ) * δ ^ (α : ℝ) / 2 := by
      simpa only [dist_eq_norm, norm_sub_rev (g z), Pi.sub_apply] using hs z hz
    apply (dist_le_norm_add_norm ..).trans
    have hle := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hδ.le (le_of_not_ge hd) α.coe_nonneg) ε.coe_nonneg
    linarith [hu x hx, hu y hy]

end DifferentialGeometry.HarmonicRadius
