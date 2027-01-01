/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Concentration
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.SpecificLimits.Basic
/-! # Exact left-limit variance and backward propagation -/
universe u v w
open Set MeasureTheory Filter TopologicalSpace
open scoped ENNReal Topology
open Set MeasureTheory Filter TopologicalSpace
open scoped ENNReal Topology
namespace Bamler.MetricFlow
variable {I : Set ℝ} {F : MetricFlow.{u} I}
/-- The independent-pair variance of the actual distinguished probability. -/
noncomputable def ConjugateHeatFlow.variance (μ : F.ConjugateHeatFlow) (t : I) : ℝ≥0∞ :=
  metricVariance (μ.probability t : Measure (F.Slice t)) (μ.probability t)
/-- Extended variance limsup along ACTUAL source times approaching T strictly
from the left. The complete-lattice limsup also handles an empty left filter. -/
noncomputable def ConjugateHeatFlow.leftVarianceLimsup (μ : F.ConjugateHeatFlow) (T : ℝ) : ℝ≥0∞ :=
  (comap (Subtype.val : I → ℝ) (𝓝[<] T)).limsup μ.variance

/-- H-concentration and left-limit variance at most B imply the exact past
bound B+H*(T-s), when ACTUAL times approach T from the left. Nontriviality of
that filter is essential and is derived from conull interval domains downstream.
No finite moment or all-times bound is assumed. -/
theorem ConjugateHeatFlow.variance_le_of_left_limsup
    (μ : F.ConjugateHeatFlow) {H : NNReal} (hH : F.IsHConcentrated H)
    {T B : ℝ} (hB : 0 ≤ B)
    [NeBot (comap (Subtype.val : I → ℝ) (𝓝[<] T))]
    (hlim : μ.leftVarianceLimsup T ≤ ENNReal.ofReal B)
    (s : I) (hs : (s : ℝ) < T) :
    μ.variance s ≤ ENNReal.ofReal (B + (H : ℝ) * (T - s)) := by
  let l := comap (Subtype.val : I → ℝ) (𝓝[<] T)
  have hbound (ε : ℝ) (hε : 0 < ε) :
      μ.variance s ≤ ENNReal.ofReal (B + ε + (H : ℝ) * (T - s)) := by
    have hsmall : ∀ᶠ t in l, μ.variance t < ENNReal.ofReal (B + ε) :=
      eventually_lt_of_limsup_lt (hlim.trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < B + ε)).mpr (by linarith)))
    have htime : ∀ᶠ t : I in l, (s : ℝ) < t ∧ (t : ℝ) < T :=
      preimage_mem_comap (Ioo_mem_nhdsLT hs)
    obtain ⟨t, ht, hst, htT⟩ := (hsmall.and htime).exists
    calc
      μ.variance s ≤ μ.variance t + ENNReal.ofReal ((H : ℝ) * ((t : ℝ) - s)) :=
        F.variance_le hH μ μ s t hst.le
      _ ≤ ENNReal.ofReal (B + ε) + ENNReal.ofReal ((H : ℝ) * (T - s)) :=
        add_le_add ht.le (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (sub_le_sub_right htT.le _) H.property))
      _ = _ := (ENNReal.ofReal_add (by linarith) (by positivity)).symm
  have hseq : Tendsto (fun n : ℕ => ENNReal.ofReal
      (B + (1 / 2 : ℝ) ^ n + (H : ℝ) * (T - s))) atTop
      (𝓝 (ENNReal.ofReal (B + (H : ℝ) * (T - s)))) := by
    apply ENNReal.tendsto_ofReal
    simpa only [add_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_add B).add_const ((H : ℝ) * (T - s))
  exact ge_of_tendsto hseq (Eventually.of_forall fun n => hbound ((1 / 2 : ℝ) ^ n)
    (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n))

/-- A past bound B+H*(T-t) gives the exact left-limit variance bound B.
No concentration, nontrivial left filter, or endpoint membership is needed. -/
theorem ConjugateHeatFlow.leftVarianceLimsup_le_of_variance_bound
    (μ : F.ConjugateHeatFlow) {H : NNReal} {T B : ℝ}
    (hv : ∀ t : I, (t : ℝ) < T → μ.variance t ≤ ENNReal.ofReal (B + (H : ℝ) * (T - t))) :
    μ.leftVarianceLimsup T ≤ ENNReal.ofReal B := by
  let l := comap (Subtype.val : I → ℝ) (𝓝[<] T)
  by_cases hl : l = ⊥
  · change l.limsup μ.variance ≤ _
    rw [hl]
    simp
  · have : NeBot l := ⟨hl⟩
    have htime : Tendsto (Subtype.val : I → ℝ) l (𝓝 T) :=
      (tendsto_comap : Tendsto (Subtype.val : I → ℝ) l (𝓝[<] T)).mono_right nhdsWithin_le_nhds
    have hb : Tendsto (fun t : I => ENNReal.ofReal (B + (H : ℝ) * (T - t))) l
        (𝓝 (ENNReal.ofReal B)) := by
      apply ENNReal.tendsto_ofReal
      simpa using (((tendsto_const_nhds : Tendsto (fun _ : I => T) l (𝓝 T)).sub htime).const_mul
        (H : ℝ)).const_add B
    have hle : ∀ᶠ t in l, μ.variance t ≤ ENNReal.ofReal (B + (H : ℝ) * (T - t)) := by
      filter_upwards [preimage_mem_comap (self_mem_nhdsWithin : Iio T ∈ 𝓝[<] T)] with t ht
      exact hv t ht
    exact (limsup_le_limsup hle).trans_eq hb.limsup_eq
end Bamler.MetricFlow
