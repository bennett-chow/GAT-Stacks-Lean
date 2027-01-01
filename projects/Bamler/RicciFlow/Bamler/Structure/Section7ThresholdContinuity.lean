/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ScalarSolitonContinuity
import RicciFlow.Bamler.Structure.SelfsimilarForward
import RicciFlow.Bamler.Structure.AlmostSolitonIdentities
import RicciFlow.Bamler.Structure.ScalarMonotonicityThreshold

/-! # Joint continuity and uniformity of the original section 7 thresholds -/

set_option autoImplicit false
noncomputable section
open Set
namespace RicciFlow.Bamler.Structure

private theorem base_constant_continuity (n : ℕ) :
    Continuous (weightedPotentialLowerConstant n) ∧
    Continuous (improvedL2TimeConstant n) ∧ Continuous (weightedSolitonTimeConstant n) ∧
    Continuous (weightedBracketScalarTimeConstant n) := by
  have hp : Continuous (weightedPotentialLowerConstant n) := by
    unfold weightedPotentialLowerConstant
    fun_prop
  have hs : Continuous (weightedEnergySourceConstant n) := by
    unfold weightedEnergySourceConstant
    fun_prop
  have hb : Continuous (weightedEnergyBoundaryConstant n) := by
    unfold weightedEnergyBoundaryConstant
    fun_prop
  have hc : Continuous (weightedCurvatureTimeConstant n) := by
    unfold weightedCurvatureTimeConstant
    fun_prop
  have hi : Continuous (improvedL2TimeConstant n) := by
    unfold improvedL2TimeConstant
    fun_prop
  refine ⟨hp, hi, ?_, ?_⟩
  · unfold weightedSolitonTimeConstant
    fun_prop
  · unfold weightedBracketScalarTimeConstant
    fun_prop

private theorem scalar_coefficient_continuity (n : ℕ) :
    Continuous (fun z : ℝ × ℝ =>
      Real.sqrt (weightedBracketScalarTimeConstant n (z.1 + 1) +
        z.1 * Real.exp (11 * (n : ℝ)))) := by
  have hc := (base_constant_continuity n).2.2.2
  fun_prop

private theorem potential_coefficient_continuity (n : ℕ) :
    Continuous (scalarSolitonPotentialConstant n) := by
  have hp := (base_constant_continuity n).1
  unfold scalarSolitonPotentialConstant
  fun_prop

private theorem band_coefficient_continuity (n : ℕ) {z : ℝ × ℝ} (hz : 0 < z.2) :
    ContinuousAt (fun z : ℝ × ℝ => selfsimilarWeightedTensorBound n z.1 z.2) z ∧
    ContinuousAt (fun z : ℝ × ℝ => weightedTraceSolitonConstant n z.1 z.2) z ∧
    ContinuousAt (fun z : ℝ × ℝ => scalarSolitonEnergyConstant n z.1 z.2) z := by
  have hi := (base_constant_continuity n).2.1
  have hs := (base_constant_continuity n).2.2.1
  have hlog : ContinuousAt (fun z : ℝ × ℝ => Real.log (z.2 ^ 2 / 2)) z :=
    ((continuousAt_snd.pow 2).div_const 2).log
      (by exact div_ne_zero (pow_ne_zero 2 hz.ne') (by norm_num))
  have hinv : ContinuousAt (fun z : ℝ × ℝ => z.2⁻¹) z :=
    continuousAt_snd.inv₀ hz.ne'
  have ht : ContinuousAt (fun z : ℝ × ℝ => selfsimilarWeightedTensorBound n z.1 z.2) z := by
    unfold selfsimilarWeightedTensorBound
    fun_prop
  have he : ContinuousAt (fun z : ℝ × ℝ => selfsimilarWeightedEnergyBound n z.1 z.2) z := by
    unfold selfsimilarWeightedEnergyBound
    fun_prop
  refine ⟨ht, ?_, ?_⟩
  · unfold weightedTraceSolitonConstant
    fun_prop
  · unfold scalarSolitonEnergyConstant
    fun_prop

private theorem scalar_threshold_continuity (n : ℕ) :
    Continuous (fun z : ℝ × ℝ => weightedScalarSolitonThreshold n z.1 z.2) := by
  have hc := scalar_coefficient_continuity n
  unfold weightedScalarSolitonThreshold
  exact (continuous_snd.div_const 2).inf
    ((continuous_snd.div (hc.add (continuous_const (y := (1 : ℝ))))
      (fun z => by change Real.sqrt _ + 1 ≠ 0; positivity)).pow 2)

private theorem tensor_threshold_continuity (n : ℕ) :
    ContinuousOn (fun z : ℝ × ℝ => weightedTensorSolitonThreshold n z.1 z.2)
      {z | 0 < z.2} := by
  intro z hz
  have hc := (band_coefficient_continuity n hz).1
  have hn := selfsimilarWeightedTensorBound_nonneg n z.1 z.2
  unfold weightedTensorSolitonThreshold
  apply ContinuousAt.continuousWithinAt
  exact ((continuousAt_snd.div_const (2 : ℝ)).inf
    ((continuousAt_snd.div (hc.add (continuousAt_const (y := (1 : ℝ)))) (by
      change selfsimilarWeightedTensorBound n z.1 z.2 + 1 ≠ 0
      positivity)).pow 2))

private theorem trace_threshold_continuity (n : ℕ) :
    ContinuousOn (fun z : ℝ × ℝ => weightedScalarTraceSolitonThreshold n z.1 z.2)
      {z | 0 < z.2} := by
  intro z hz
  have hc := (scalar_coefficient_continuity n).continuousAt (x := z)
  have hd := (band_coefficient_continuity n hz).2.1
  have hdpos := weightedTraceSolitonConstant_pos n z.1 z.2
  unfold weightedScalarTraceSolitonThreshold
  apply ContinuousAt.continuousWithinAt
  exact ((continuousAt_snd.div_const (2 : ℝ)).inf
    ((((continuousAt_snd.pow 2).div ((continuousAt_const (y := (2 : ℝ))).mul
      (hc.add (continuousAt_const (y := (1 : ℝ)))))
      (by
        change 2 * (Real.sqrt _ + 1) ≠ 0
        positivity)).pow 2).inf
        ((continuousAt_snd.div ((continuousAt_const (y := (4 : ℝ))).mul
          (hd.add (continuousAt_const (y := (1 : ℝ)))))
          (by
            change 4 * (weightedTraceSolitonConstant n z.1 z.2 + 1) ≠ 0
            positivity)).pow 4)))

/-- The original forward threshold is continuous also at zero tolerance. -/
theorem continuous_nashSelfsimilarThreshold (n : ℕ) :
    Continuous (fun z : ℝ × ℝ => nashSelfsimilarThreshold n z.1 z.2) := by
  have hc : Continuous (fun z : ℝ × ℝ => scalarSolitonL1Threshold n (z.1 + 1) z.2) :=
    (continuous_scalarSolitonL1Threshold n).comp
      ((continuous_fst.add continuous_const).prodMk continuous_snd)
  unfold nashSelfsimilarThreshold
  exact (continuous_snd.div_const _).inf
    ((hc.div_const 2).inf ((hc.mul continuous_snd).div_const 2))

/-- The four unchanged weighted thresholds vary jointly on positive tolerance. -/
theorem continuousOn_almostSolitonIdentitiesThreshold (n : ℕ) :
    ContinuousOn (fun z : ℝ × ℝ => almostSolitonIdentitiesThreshold n z.1 z.2)
      {z | 0 < z.2} := by
  have hh : Continuous (fun z : ℝ × ℝ => weightedHeatSolitonThreshold n z.1 z.2) := by
    unfold weightedHeatSolitonThreshold
    exact (continuous_snd.div_const 2).inf
      ((scalar_threshold_continuity n).comp (continuous_fst.prodMk (continuous_snd.pow 2)))
  unfold almostSolitonIdentitiesThreshold
  exact (tensor_threshold_continuity n).inf
    (hh.continuousOn.inf ((scalar_threshold_continuity n).continuousOn.inf
      (trace_threshold_continuity n)))

/-- Positive tolerance controls every logarithm and inverse in the same threshold. -/
theorem continuousOn_scalarAlmostMonotonicityThreshold (n : ℕ) :
    ContinuousOn (fun z : ℝ × ℝ => scalarAlmostMonotonicityThreshold n z.1 z.2)
      {z | 0 < z.2} := by
  intro z hz
  have hc := (scalar_coefficient_continuity n).continuousAt (x := z)
  have hk := ((potential_coefficient_continuity n).comp continuous_fst).continuousAt (x := z)
  have hd := (band_coefficient_continuity n hz).2.1
  have he := (band_coefficient_continuity n hz).2.2
  have hinv : ContinuousAt (fun z : ℝ × ℝ => z.2⁻¹) z :=
    continuousAt_snd.inv₀ (ne_of_gt hz)
  let A := fun z : ℝ × ℝ => scalarSolitonEnergyConstant n z.1 z.2 + 3 +
    scalarSolitonPotentialConstant n z.1 * z.2⁻¹ ^ 2 *
      Real.sqrt (weightedBracketScalarTimeConstant n (z.1 + 1) +
        z.1 * Real.exp (11 * (n : ℝ)))
  let B := fun z : ℝ × ℝ => 2 * scalarSolitonPotentialConstant n z.1 * |z.2⁻¹| *
    weightedTraceSolitonConstant n z.1 z.2
  have hA : ContinuousAt A z := by dsimp only [A]; fun_prop
  have hB : ContinuousAt B z := by dsimp only [B]; fun_prop
  have hk0 := scalarSolitonPotentialConstant_nonneg n z.1
  have he0 := scalarSolitonEnergyConstant_nonneg n z.1 z.2
  have hd0 := weightedTraceSolitonConstant_pos n z.1 z.2
  have hA0 : 0 ≤ A z := by dsimp only [A]; positivity
  have hB0 : 0 ≤ B z := by dsimp only [B]; positivity
  change ContinuousWithinAt
    (fun z => min (z.2 / 2)
      (min ((z.2 / (2 * (A z + 1))) ^ 2) ((z.2 / (2 * (B z + 1))) ^ 4))) _ z
  apply ContinuousAt.continuousWithinAt
  exact ((continuousAt_snd.div_const (2 : ℝ)).inf
    (((continuousAt_snd.div ((continuousAt_const (y := (2 : ℝ))).mul
      (hA.add (continuousAt_const (y := (1 : ℝ)))))
      (by change 2 * (A z + 1) ≠ 0; positivity)).pow 2).inf
        ((continuousAt_snd.div ((continuousAt_const (y := (2 : ℝ))).mul
          (hB.add (continuousAt_const (y := (1 : ℝ)))))
          (by change 2 * (B z + 1) ≠ 0; positivity)).pow 4)))

/-- A compact positive-tolerance budget has one threshold for all three results. -/
theorem exists_uniform_section7Thresholds_on_isCompact (n : ℕ)
    {B : Set (ℝ × ℝ)} (hB : IsCompact B) (hpos : B ⊆ {z | 0 < z.2}) :
    ∃ η > 0, ∀ z ∈ B, ∀ δ ∈ Ioc (0 : ℝ) η,
      δ ≤ nashSelfsimilarThreshold n z.1 z.2 ∧
      δ ≤ almostSolitonIdentitiesThreshold n z.1 z.2 ∧
      δ ≤ scalarAlmostMonotonicityThreshold n z.1 z.2 := by
  have hc : ContinuousOn (fun z : ℝ × ℝ => min (nashSelfsimilarThreshold n z.1 z.2)
      (min (almostSolitonIdentitiesThreshold n z.1 z.2)
        (scalarAlmostMonotonicityThreshold n z.1 z.2))) B :=
    (continuous_nashSelfsimilarThreshold n).continuousOn.inf
      (((continuousOn_almostSolitonIdentitiesThreshold n).mono hpos).inf
        ((continuousOn_scalarAlmostMonotonicityThreshold n).mono hpos))
  obtain ⟨η, hη, hbound⟩ := hB.exists_forall_le' hc (fun z hz =>
    lt_min (nashSelfsimilarThreshold_pos n z.1 (hpos hz))
      (lt_min (almostSolitonIdentitiesThreshold_pos n z.1 (hpos hz))
        (scalarAlmostMonotonicityThreshold_pos n z.1 (hpos hz))))
  refine ⟨η, hη, ?_⟩
  intro z hz δ hδ
  have hh := hδ.2.trans (hbound z hz)
  exact ⟨hh.trans (min_le_left _ _),
    (hh.trans (min_le_right _ _)).trans (min_le_left _ _),
    (hh.trans (min_le_right _ _)).trans (min_le_right _ _)⟩

end RicciFlow.Bamler.Structure
