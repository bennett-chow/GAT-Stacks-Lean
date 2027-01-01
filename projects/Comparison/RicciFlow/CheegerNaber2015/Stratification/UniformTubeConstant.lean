/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.RicciTubeReduction

/-! A single quantitative-stratification constant for all stratum ranks. -/

noncomputable section

open Set MeasureTheory Metric Manifold
open scoped NNReal ENNReal ContDiff Manifold

universe u

namespace DifferentialGeometry

open Integral.Measure Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison

local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- A single constant works for all stratum indices. Above dimension n the exponent is
nonpositive and the direct Bishop bound on the ambient radius-two ball suffices. -/
theorem exists_rank_uniform_stratum_tube_bound_of_volume_cone
    {n : ℕ} (hn : 0 < n) {v ε η : ℝ} (hv : 0 < v) (hε : 0 < ε) (hη : 0 < η)
    (hVC : HasVolumeConeRigidity.{u} n v) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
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
  classical
  choose D hD HD using fun k =>
    exists_quantitative_stratum_tube_bound_of_volume_cone hn k hv hε hη hVC
  let S := ∑ j ∈ Finset.range (n+1), D j
  let V := modelVolume (-1) n 2
  let C := max 1 (max V S)
  refine ⟨C, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro k M tm cm sm t2 tt sc co g hg hRic
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro p hnc
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simpa using hn.ne'⟩
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 n) M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MetricSpace M := .ofT0PseudoMetricSpace M
  let : ProperSpace M := hg.properSpace_toPseudoMetricSpace
  intro r hr hr₁
  by_cases hk : k ≤ n
  · have hDS : D k ≤ S := Finset.single_le_sum (fun j _ => (hD j).le)
      (Finset.mem_range.mpr (by omega))
    have hDC : D k ≤ C := hDS.trans ((le_max_right _ _).trans (le_max_right _ _))
    exact (HD k M g hg hRic p hnc r hr hr₁).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hDC) _)
  · let U := riemannianBallOf g p 1
    have hball (s : ℝ) : riemannianBallOf g p s = ball p s := by
      ext z
      change edist p z < ENNReal.ofReal s ↔ dist z p < s
      rw [edist_comm, edist_lt_ofReal]
    have hsub := (thickening_subset_of_subset (r : ℝ) (inter_subset_right
      (s := quantitativeStratum k ε r M) (t := U))).trans (thickening_mono
      (show (r : ℝ) ≤ 1 from hr₁) _)
    have hU : thickening 1 U ⊆ riemannianBallOf g p 2 := by
      simpa only [U, hball, one_add_one_eq_two] using thickening_ball p 1 1
    have hRic' : RicciBoundedBelow g (((Module.finrank ℝ (Euc n) - 1 : ℕ) : ℝ) * (-1)) := by
      simpa only [finrank_euclideanSpace_fin, mul_neg_one] using hRic
    have hvol := (riemannianBallOf_volume_model_comparison g hg (-1) hRic' p
      (by norm_num : (0 : ℝ) < 2) le_rfl (by norm_num)).2
    rw [finrank_euclideanSpace_fin] at hvol
    have hVC' : V ≤ C := (le_max_left V S).trans (le_max_right _ _)
    have he : (n : ℝ) - k - η ≤ 0 := by
      have hnk : (n : ℝ) < k := by exact_mod_cast (lt_of_not_ge hk)
      linarith
    have hp := Real.one_le_rpow_of_pos_of_le_one_of_nonpos (show 0 < (r : ℝ) from hr)
      (show (r : ℝ) ≤ 1 from hr₁) he
    exact ((measure_mono (hsub.trans hU)).trans hvol).trans
      ((ENNReal.ofReal_le_ofReal hVC').trans (le_mul_of_one_le_right zero_le
        (by simpa using ENNReal.ofReal_le_ofReal hp)))

end DifferentialGeometry
