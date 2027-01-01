/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.VolumeConeHypothesis
import RicciFlow.CheegerNaber2015.Stratification.TubeBudget
import RicciFlow.CheegerNaber2015.Stratification.RicciScaledNets
import RicciFlow.CheegerNaber2015.CodimensionTwo.Growth.SmoothTransfer

/-! Theorem 7.4 reduced to the single quantified almost-volume-cone rigidity theorem. -/

noncomputable section

open Set MeasureTheory Metric Manifold
open scoped NNReal ENNReal ContDiff Manifold

universe u

namespace DifferentialGeometry

open Integral.Measure Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison

local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

private theorem exists_initial_scale (k : ℕ) {t L : ℝ} (ht : 0 < t) (hL : 1 ≤ L) :
    let D : ℝ≥0 := 2 * 4 ^ (k + 1)
    ∃ a : ℝ≥0, 0 < a ∧ 4 ^ k * a ≤ 1 ∧ 2 * (a : ℝ) ≤ 1 ∧
      ((D * a : ℝ≥0) : ℝ) ≤ t ∧ L * (D * a : ℝ≥0) ≤ 2 := by
  intro D
  have hD : (0 : ℝ) < D := by dsimp [D]; positivity
  have hL₀ := zero_lt_one.trans_le hL
  let w : ℝ := min (1 / (2 * (4 : ℝ) ^ k)) (min (t / D) (1 / (L * D)))
  have hw : 0 < w := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have h₁ := (le_div_iff₀ (by positivity : 0 < 2 * (4 : ℝ) ^ k)).mp
    (min_le_left _ _ : w ≤ 1 / (2 * 4 ^ k))
  have h₂ := (le_div_iff₀ hD).mp ((min_le_right _ _).trans (min_le_left _ _) : w ≤ t / D)
  have h₃ := (le_div_iff₀ (mul_pos hL₀ hD)).mp
    ((min_le_right _ _).trans (min_le_right _ _) : w ≤ 1 / (L * D))
  have hp : 1 ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have h₄ := mul_le_mul_of_nonneg_left hp hw.le
  refine ⟨⟨w, hw.le⟩, hw, ?_, ?_, ?_, ?_⟩
  · change (4 : ℝ) ^ k * w ≤ 1
    nlinarith [mul_pos (pow_pos (by norm_num : (0 : ℝ) < 4) k) hw]
  · change 2 * w ≤ 1
    nlinarith
  · exact (mul_comm _ _).le.trans h₂
  · change L * ((D : ℝ) * w) ≤ 2
    linarith only [show L * ((D : ℝ) * w) ≤ 1 by convert h₃ using 1; ring]

/-- If the centered Cheeger–Colding almost-volume-cone input holds with its genuine original
volume ratios, the full Theorem 7.4 tube inequality holds uniformly for every manifold, every
observation radius and its actual Riemannian volume. -/
theorem exists_quantitative_stratum_tube_bound_of_volume_cone
    {n : ℕ} (hn : 0 < n) (k : ℕ) {v ε η : ℝ} (hv : 0 < v) (hε : 0 < ε) (hη : 0 < η)
    (hVC : HasVolumeConeRigidity.{u} n v) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 n) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 n) M) (hg : RiemannianMetricComplete g),
      RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ)) →
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      ∀ p : M, v ≤ (riemannianVolumeMeasure (𝓡 n) M g).real (riemannianBallOf g p 1) →
      letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 n) M
      letI : PseudoMetricSpace M := g.toPseudoMetricSpace
      letI : MetricSpace M := .ofT0PseudoMetricSpace M
      letI : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simpa using hn.ne'⟩
      letI : ProperSpace M := hg.properSpace_toPseudoMetricSpace
      HasQuantitativeStratumTubeBound (riemannianVolumeMeasure (𝓡 n) M g)
        (riemannianBallOf g p 1) n k ε η C := by
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simpa using hn.ne'⟩
  let N := ricciUnitScaleCoverBound n 1
  obtain ⟨γ, ξ, hγ, hγ₁, hξ, H⟩ := exists_tube_bound_of_cone_scale_budget.{u} n k N hη hε
  obtain ⟨L, δ, t, hL, hδ, ht, hrig⟩ := hVC ξ hξ
  obtain ⟨m, hm⟩ := exists_volume_window_length hγ₁ hL
  let D : ℝ≥0 := 2 * 4 ^ (k + 1)
  obtain ⟨a, ha, hak, ha₂, haD, ham⟩ := exists_initial_scale k ht hL
  let V := modelVolume (-1) n 2
  have hV : 0 < V := modelVolume_pos hn (by norm_num) ⟨by norm_num, by norm_num⟩
  let K := ⌊(m : ℝ) * Real.log (V / v) / δ⌋₊
  let B := euclideanUnitBallVolume n * Real.exp (n - 1 : ℕ) * 2 ^ n
  have hB : 0 ≤ B := by dsimp [B]; positivity [euclideanUnitBallVolume_pos n]
  obtain ⟨C, hC, HC⟩ := H a ha hak K B V hB hV.le
  refine ⟨C, hC, ?_⟩
  intro M tm cm sm t2 tt sc co g hg hRic
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro p hnc
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 n) M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MetricSpace M := .ofT0PseudoMetricSpace M
  let : ProperSpace M := hg.properSpace_toPseudoMetricSpace
  let μ := riemannianVolumeMeasure (𝓡 n) M g
  have hball (x : M) (s : ℝ) : riemannianBallOf g x s = ball x s := by
    ext z
    change edist x z < ENNReal.ofReal s ↔ dist z x < s
    rw [edist_comm, edist_dist, ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg]
  have hRic' : RicciBoundedBelow g (((Module.finrank ℝ (Euc n) - 1 : ℕ) : ℝ) * (-1)) := by
    simpa only [finrank_euclideanSpace_fin, mul_neg_one] using hRic
  rw [hball]
  apply HC M μ p
  · intro x hx s hs hs₁ l hl
    simpa [N, finrank_euclideanSpace_fin] using hasBallNet_scaled_of_ricci_lower g hg x
      (κ := 1) (by norm_num) (by simpa using hRic') hl (r := (s : ℝ)) hs hs₁
  · intro x hx s hs hsa
    rw [← hball]
    have Hs := volume_ball_le_euclidean_pow_of_unit_ricci_deficit hn g hg hRic x
      (mul_pos (by norm_num : (0 : ℝ) < 2) (show (0 : ℝ) < s from hs))
      ((mul_le_mul_of_nonneg_left (show (s : ℝ) ≤ a from hsa)
        (by norm_num : (0 : ℝ) ≤ 2)).trans ha₂)
    simpa only [B, mul_pow, ← mul_assoc] using Hs
  · apply (measure_mono (thickening_ball p 1 1)).trans
    rw [show (1 : ℝ) + 1 = 2 by norm_num, ← hball]
    have HV := (riemannianBallOf_volume_model_comparison g hg (-1) hRic' p
      (by norm_num : (0 : ℝ) < 2) le_rfl (by norm_num)).2
    simpa only [finrank_euclideanSpace_fin] using HV
  · intro J x hx
    have hx' : x ∈ riemannianBallOf g p 1 := hball p 1 ▸ hx.2
    have hh := exceptional_cone_scales_card_le_of_volume_rigidity g hg (κ := 1) (ε := ξ)
      (by norm_num) hv
      hRic' p hnc hx' hγ hγ₁.le ha (D := D) (by dsimp [D]; positivity) hL hδ ham m hm
    have hsize (i : ℕ) : ((D * geometricRadius a γ i : ℝ≥0) : ℝ) ≤ t := by
      have hh₀ := geometricRadius_antitone a hγ₁.le (Nat.zero_le i)
      have hi : geometricRadius a γ i ≤ a := by simpa [geometricRadius] using hh₀
      exact (mul_le_mul_of_nonneg_left (show (geometricRadius a γ i : ℝ) ≤ a from hi)
        D.property).trans haD
    have hQ := hh (fun i => hrig M g hg hRic p hnc x hx' _
      (mul_pos (by dsimp [D]; positivity) (mul_pos (pow_pos hγ _) ha)) (hsize i)) J
    simpa only [finrank_euclideanSpace_fin] using hQ

end DifferentialGeometry
