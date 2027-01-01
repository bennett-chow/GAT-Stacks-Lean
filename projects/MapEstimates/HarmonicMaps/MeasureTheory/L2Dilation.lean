/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Analysis.Integration.Lp.AffineDilation
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-!
# Strong L2 continuity of expanding affine dilations

Convert the pinned sequential dilation theorem to the one-sided neighborhood
filter, then restrict to any bounded set. No continuity of the L2 datum is
required.
-/

noncomputable section

open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

namespace MeasureTheory

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The actual L² error tends to zero for every expanding affine dilation
whose scale approaches one from above. -/
theorem tendsto_eLpNorm_comp_add_smul_sub_on_ball_nhdsWithin_one
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : MemLp f 2 volume)
    (c : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    Tendsto (fun r : ℝ => eLpNorm (fun x => f ((1 - r) • c + r • x) - f x) 2
      (volume.restrict (ball c R))) (𝓝[Ici 1] (1 : ℝ)) (𝓝 0) := by
  apply Filter.tendsto_iff_seq_tendsto.mpr
  intro rn hrn
  have hr : Tendsto rn atTop (𝓝 (1 : ℝ)) :=
    tendsto_nhds_of_tendsto_nhdsWithin hrn
  have hm : Tendsto (fun n => max 1 (rn n)) atTop (𝓝 (1 : ℝ)) := by
    simpa only [max_self] using (tendsto_const_nhds (x := (1 : ℝ))).max hr
  have h := tendsto_eLpNorm_comp_add_smul_sub_on_ball hf c R
    (fun n => le_max_left 1 (rn n)) hm
  apply h.congr'
  filter_upwards [eventually_mem_of_tendsto_nhdsWithin hrn] with n hn
  change eLpNorm (fun x => f ((1 - max 1 (rn n)) • c + max 1 (rn n) • x) - f x)
    2 (volume.restrict (ball c R)) =
    eLpNorm (fun x => f ((1 - rn n) • c + rn n • x) - f x)
      2 (volume.restrict (ball c R))
  rw [max_eq_right hn]

/-- Strong L² dilation continuity holds on any bounded restriction. The
ambient function is genuinely globally L²; later zero-extension applications
obtain that hypothesis from an L² function on its original measurable domain. -/
theorem tendsto_eLpNorm_comp_add_smul_sub_on_bounded_nhdsWithin_one
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : MemLp f 2 volume)
    (c : EuclideanSpace ℝ (Fin d)) {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : Bornology.IsBounded S) :
    Tendsto (fun r : ℝ => eLpNorm (fun x => f ((1 - r) • c + r • x) - f x) 2
      (volume.restrict S)) (𝓝[Ici 1] (1 : ℝ)) (𝓝 0) := by
  obtain ⟨R, hR⟩ := hS.subset_ball c
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_eLpNorm_comp_add_smul_sub_on_ball_nhdsWithin_one hf c R)
    (fun _ => zero_le)
  intro r
  exact eLpNorm_mono_measure _ (Measure.restrict_mono_set volume hR)

end MeasureTheory
end
