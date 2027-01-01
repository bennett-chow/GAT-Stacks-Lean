/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.MetricSpace.PointwiseLipschitz

/-! The exact Leibniz upper bound for actual pointwise slopes. -/
noncomputable section
open Set Filter Metric
open scoped ENNReal NNReal Topology
namespace Metric

/-- The slope of a product is bounded by the two actual slopes with the
pointwise absolute values of the other factors. -/
theorem pointwiseLipschitz_mul_le
    {X : Type*} [MetricSpace X] {F G : X → ℝ} {A B : ℝ≥0}
    (hF : LipschitzWith A F) (hG : LipschitzWith B G) (x : X) :
    pointwiseLipschitz (fun y => F y * G y) x ≤
      ENNReal.ofReal (|F x| * (pointwiseLipschitz G x).toReal +
        |G x| * (pointwiseLipschitz F x).toReal) := by
  let a := (pointwiseLipschitz F x).toReal
  let b := (pointwiseLipschitz G x).toReal
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hb : 0 ≤ b := ENNReal.toReal_nonneg
  have hεbound (ε : ℝ) (hε : 0 < ε) :
      pointwiseLipschitz (fun y => F y * G y) x ≤
        ENNReal.ofReal (|F x| * (b + ε) + (|G x| + ε) * (a + ε)) := by
    obtain ⟨r, hr, hFr⟩ := hF.exists_local_bound_of_pointwise_lt x
      (show (pointwiseLipschitz F x).toReal < a + ε by dsimp only [a]; linarith)
    obtain ⟨s, hs, hGs⟩ := hG.exists_local_bound_of_pointwise_lt x
      (show (pointwiseLipschitz G x).toReal < b + ε by dsimp only [b]; linarith)
    have hev : ∀ᶠ y in 𝓝 x, |G y| < |G x| + ε :=
      hG.continuous.continuousAt.abs.tendsto.eventually (gt_mem_nhds (by linarith))
    obtain ⟨t, ht, hGt⟩ := Metric.eventually_nhds_iff.mp hev
    apply pointwiseLipschitz_le_of_local_bound _ _ (by positivity)
      (lt_min (lt_min hr hs) ht)
    intro y hy
    have hyr := hy.trans_le ((min_le_left (min r s) t).trans (min_le_left r s))
    have hys := hy.trans_le ((min_le_left (min r s) t).trans (min_le_right r s))
    have hyt := hy.trans_le (min_le_right (min r s) t)
    have hg := (hGt (show dist y x < t by simpa only [dist_comm] using hyt)).le
    calc
      dist (F x * G x) (F y * G y) =
          |F x * (G x - G y) + G y * (F x - F y)| := by
        rw [Real.dist_eq]
        congr 1
        ring
      _ ≤ |F x| * |G x - G y| + |G y| * |F x - F y| := by
        simpa only [abs_mul] using abs_add_le (F x * (G x - G y)) (G y * (F x - F y))
      _ ≤ |F x| * ((b + ε) * dist x y) + (|G x| + ε) * ((a + ε) * dist x y) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left (by simpa only [Real.dist_eq] using hGs y hys)
            (abs_nonneg _)
        · exact mul_le_mul hg (by simpa only [Real.dist_eq] using hFr y hyr)
            (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hc : Continuous (fun ε : ℝ =>
      ENNReal.ofReal (|F x| * (b + ε) + (|G x| + ε) * (a + ε))) :=
    ENNReal.continuous_ofReal.comp (by fun_prop)
  have hlim : Tendsto (fun ε : ℝ =>
      ENNReal.ofReal (|F x| * (b + ε) + (|G x| + ε) * (a + ε))) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal (|F x| * b + |G x| * a))) := by
    simpa only [add_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have he : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  exact ge_of_tendsto hlim (he.mono fun ε hε => hεbound ε hε)
end Metric
