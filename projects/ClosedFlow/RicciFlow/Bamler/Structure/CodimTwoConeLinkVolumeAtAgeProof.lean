/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoConeSliceLimitSingleAge

/-! # `eq_vol_link` at one age

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `eq_vol_link` (lines 5762 and
5841–5856). Proof of the frozen child `CodimTwoConeLinkVolumeAtAgeStatementGen E n` of
`codimTwoConeSliceLimitGen_of_singleAge`: the proof of `codimTwoConeLinkVolumeGen_of_gaussian`
with the further subsequence the identity, over the proved Gaussian half-space mass
`codimTwoConeGaussian_halfSpace`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    MeasurableSpace X.M := borel _
private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    BorelSpace X.M := ⟨rfl⟩

/-- **`eq_vol_link` at one age (lines 5841–5856).** Late slice measures are probability
measures, so `#L · γ(K) ≤ 1` for compact `K ⊂ {s > 0}`, and tightness on the chart images gives
`#L · γ({s > 0}) ≥ 1`; with `γ({s > 0}) = e^{-W}/2` this is `#L = 2 e^{W}`. -/
theorem codimTwoConeLinkVolumeAtAgeGen (n : ℕ) :
    CodimTwoConeLinkVolumeAtAgeStatementGen.{u} E n := by
  intro hE Y X htol σ hσ W a ha Link _ chart hmass htight
  have hn : 1 ≤ n := by
    by_contra h
    exact (X 0).not_finrank_le_one hE (by omega)
  set c : ℝ≥0∞ := (Fintype.card Link : ℝ≥0∞) with hc
  set G := codimTwoConeGaussian n W a
  have hprob := CodimTwoBadRowGen.eventually_isProbabilityMeasure_slice X htol
    (a := a) (by linarith [ha.1])
  have hprobF := hσ.tendsto_atTop.eventually hprob
  -- every compact subset has cone mass at most one
  have hle (K : Set (ℝ × EuclideanSpace ℝ (Fin (codimTwoSplitDim n)))) (hK : IsCompact K)
      (hKs : K ⊆ {z | 0 < z.1}) : c * G K ≤ 1 :=
    le_of_tendsto (hmass K hK hKs) (hprobF.mono fun _ h => prob_le_one)
  have hupper : c * G {z | 0 < z.1} ≤ 1 := by
    rw [← iUnion_codimTwoHalfSpaceBox, (monotone_codimTwoHalfSpaceBox _).measure_iUnion,
      ENNReal.mul_iSup]
    exact iSup_le fun m => hle _ (isCompact_codimTwoHalfSpaceBox _ m)
      (codimTwoHalfSpaceBox_subset _ m)
  have hlower : 1 ≤ c * G {z | 0 < z.1} := by
    refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
    obtain ⟨K, hK, hKs, hev⟩ := htight η hη
    have hlim := (hmass K hK hKs).add (tendsto_const_nhds (x := ENNReal.ofReal η))
    have h1 : 1 ≤ c * G K + ENNReal.ofReal η := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [hev, hprobF] with i hi hp
      calc (1 : ℝ≥0∞) = _ := measure_univ.symm
        _ ≤ _ := by
          rw [← union_compl_self (⋃ b, chart i b '' K)]
          exact measure_union_le _ _
        _ ≤ _ := add_le_add le_rfl hi
    calc (1 : ℝ≥0∞) ≤ c * G K + ENNReal.ofReal η := h1
      _ ≤ c * G {z | 0 < z.1} + η := by
        rw [ENNReal.ofReal_coe_nnreal]
        gcongr
  have heq : c * G {z | 0 < z.1} = 1 := le_antisymm hupper hlower
  rw [codimTwoConeGaussian_halfSpace n hn W a (by linarith [ha.1]), hc,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_one,
    ENNReal.ofReal_eq_ofReal_iff (by positivity) zero_le_one] at heq
  rw [Real.exp_neg] at heq
  have hexp := Real.exp_pos W
  field_simp at heq
  linarith

end RicciFlow.Bamler.Structure
