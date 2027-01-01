/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairCompactnessVariance
import RicciFlow.Bamler.MetricFlow.MassDistributionSequence
import Mathlib.Analysis.SpecificLimits.Basic
/-! # Uniform compact slice control from exact Definition 7.1 -/
universe u v w q a
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlowPair
/-- Each fixed time of a fully defined controlled class lies in one compact
metric-measure class and has one finite variance bound, uniformly over all representatives. -/
theorem exists_compact_slice_control
    {I : Set ℝ} (hI : OrdConnected I) (hbounded : BddAbove I)
    (H V : NNReal) (b : ℝ → ℝ) {r : ℝ} (hr : 0 < r)
    (hb : ∀ ε ∈ Ioc (0 : ℝ) 1, 0 < b ε) (t : I) :
    ∃ K : Set (MetricMeasureSpace.{u}), IsCompact K ∧ ∃ W : NNReal,
      ∀ (P : MetricFlowPair.{u} I) (hP : P.CompactnessBounds I H V b r),
        MetricMeasureSpace.ofProbabilityMeasure
          (P.conjugate.probability ⟨t, hP.fully t.2⟩) ∈ K ∧
        metricVariance (P.conjugate.probability ⟨t, hP.fully t.2⟩ :
          Measure (P.flow.Slice ⟨t, hP.fully t.2⟩))
          (P.conjugate.probability ⟨t, hP.fully t.2⟩) ≤ W := by
  have htT : (t : ℝ) ≤ sSup I := le_csSup hbounded t.2
  rcases htT.eq_or_lt with heq | hlt
  · let W : NNReal := ⟨(V : ℝ) * r ^ 2, mul_nonneg V.property (sq_nonneg r)⟩
    refine ⟨Compactness.metricMeasureClass r V b,
      Compactness.isCompact_metricMeasureClass hr V b hb, W, ?_⟩
    intro P hP
    have htop : sSup I ∈ I := heq ▸ t.2
    have htprob : (⟨(t : ℝ), hP.fully t.2⟩ : P.times) =
        ⟨sSup I, hP.fully htop⟩ := Subtype.ext heq
    rw [htprob]
    refine ⟨Compactness.mem_metricMeasureClass_of_hasVarianceMassBounds _ (hP.terminal htop), ?_⟩
    exact (hP.terminal htop).1.trans_eq (show ENNReal.ofReal (W : ℝ) =
      (W : ℝ≥0∞) from ENNReal.ofReal_coe_nnreal)
  · obtain ⟨v, hvI, htv⟩ := exists_lt_of_lt_csSup (show I.Nonempty from ⟨(t : ℝ), t.2⟩) hlt
    let u : ℝ := ((t : ℝ) + v) / 2
    have htu : (t : ℝ) < u := by dsimp [u]; linarith
    have huv : u < v := by dsimp [u]; linarith
    have huI : u ∈ I := hI.out t.2 hvI ⟨htu.le, huv.le⟩
    have huT : u < sSup I := huv.trans_le (le_csSup hbounded hvI)
    let W : NNReal := ⟨(V : ℝ) * r ^ 2 + (H : ℝ) * (sSup I - t),
      add_nonneg (mul_nonneg V.property (sq_nonneg r))
        (mul_nonneg H.property (sub_nonneg.mpr htT))⟩
    let τ (n : ℕ) : ℝ := (u - t) * (1 / 2 : ℝ) ^ n
    have hτ (n : ℕ) : 0 < τ n := mul_pos (sub_pos.mpr htu) (pow_pos (by norm_num) n)
    have hτle (n : ℕ) : τ n ≤ u - t := by
      exact mul_le_of_le_one_right (sub_nonneg.mpr htu.le)
        (pow_le_one₀ (by norm_num) (by norm_num))
    have hτlim : Tendsto τ atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
          (by norm_num : (1/2 : ℝ) < 1)).const_mul (u - t)
    obtain ⟨b', _, hb'⟩ := MetricFlow.exists_compact_class_of_future_sequence H W τ hτ hτlim
    obtain ⟨hK, hmem⟩ := hb' (r := 1) (by norm_num)
    refine ⟨Compactness.metricMeasureClass 1 W b', hK, W, ?_⟩
    intro P hP
    have hvar (s : I) (hts : (t : ℝ) ≤ s) (hsT : (s : ℝ) < sSup I) :
        metricVariance (P.conjugate.probability ⟨s, hP.fully s.2⟩ :
          Measure (P.flow.Slice ⟨s, hP.fully s.2⟩))
          (P.conjugate.probability ⟨s, hP.fully s.2⟩) ≤ (W : ℝ≥0∞) := by
      have hv := hP.variance_le_of_lt hI hbounded ⟨s, hP.fully s.2⟩ hsT
      apply hv.trans
      rw [← ENNReal.ofReal_coe_nnreal]
      apply ENNReal.ofReal_le_ofReal
      dsimp [W]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub_left hts _) H.property)
    have htvar := hvar t le_rfl hlt
    refine ⟨?_, htvar⟩
    apply hmem P.flow hP.concentrated P.conjugate ⟨t, hP.fully t.2⟩
    · simpa only [one_pow, mul_one, ENNReal.ofReal_coe_nnreal] using htvar
    · intro n
      have hts : (t : ℝ) < t + τ n := lt_add_of_pos_right _ (hτ n)
      have hsu : (t : ℝ) + τ n ≤ u := by linarith [hτle n]
      have hsI : (t : ℝ) + τ n ∈ I := hI.out t.2 huI ⟨hts.le, hsu⟩
      refine ⟨⟨t + τ n, hP.fully hsI⟩, ?_, ?_⟩
      · simp
      · simpa only [one_pow, mul_one, ENNReal.ofReal_coe_nnreal] using
          hvar ⟨t + τ n, hsI⟩ hts.le (hsu.trans_lt huT)
end Bamler.MetricFlowPair
