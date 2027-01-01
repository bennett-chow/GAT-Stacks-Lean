/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.OriginalTubeTheorem

/-! Every point of the observation ball has a based conical scale bounded away from zero. -/
noncomputable section
open Set Manifold Metric MeasureTheory
open scoped ENNReal NNReal ContDiff Manifold
namespace DifferentialGeometry
open Integral.Measure Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
universe u

theorem exists_uniform_lower_bound_for_conical_scale {n : ℕ} (hn : 0 < n)
    {v ε : ℝ} (hv : 0 < v) (hε : 0 < ε) :
    ∃ b : ℝ≥0, 0 < b ∧ ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (Euc n) M]
      [IsManifold (𝓡 n) ∞ M] [T2Space M] [T2Space (TangentBundle (𝓡 n) M)]
      [SigmaCompactSpace M] [ConnectedSpace M] (g : SmoothRiemannianMetric (𝓡 n) M)
      (_hg : RiemannianMetricComplete g), RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ)) →
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      ∀ p : M, v ≤ (riemannianVolumeMeasure (𝓡 n) M g).real (riemannianBallOf g p 1) →
      letI := Manifold.metrizableSpace (𝓡 n) M
      letI := g.toPseudoMetricSpace
      letI := MetricSpace.ofT0PseudoMetricSpace M
      ∀ x ∈ riemannianBallOf g p 1, ∃ s : ℝ≥0, b ≤ s ∧ s ≤ 1 ∧ HasBasedConeChart 0 ε s x := by
  classical
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simpa using hn.ne'⟩
  obtain ⟨L, δ, t, hL, hδ, ht, hrig⟩ := hasVolumeConeRigidity_of_pos.{u} hn hv ε hε
  let γ : ℝ≥0 := 1 / 2
  have hγ : 0 < γ := by norm_num [γ]
  have hγ1 : γ < 1 := by norm_num [γ]
  have hLp : 0 < L := zero_lt_one.trans_le hL
  let a : ℝ≥0 := ⟨min 1 (min t L⁻¹), (lt_min zero_lt_one (lt_min ht (inv_pos.mpr hLp))).le⟩
  have ha : 0 < a := lt_min zero_lt_one (lt_min ht (inv_pos.mpr hLp))
  have hat : (a : ℝ) ≤ t := (min_le_right _ _).trans (min_le_left ..)
  have haL : (a : ℝ) ≤ L⁻¹ := (min_le_right _ _).trans (min_le_right ..)
  obtain ⟨m, hm⟩ := exists_volume_window_length hγ1 hL
  let K := ⌊(m : ℝ) * Real.log (modelVolume (-1) n 2 / v) / δ⌋₊
  let s := geometricRadius a γ
  have hs (i : ℕ) : 0 < s i := mul_pos (pow_pos hγ _) ha
  have hsa (i : ℕ) : s i ≤ a := by
    simpa [s, geometricRadius] using geometricRadius_antitone a hγ1.le (Nat.zero_le i)
  refine ⟨s K, hs K, ?_⟩
  intro M _ _ _ _ _ _ _ g hg hRic
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro p hvp
  let := Manifold.metrizableSpace (𝓡 n) M
  let := g.toPseudoMetricSpace
  let := MetricSpace.ofT0PseudoMetricSpace M
  intro x hx
  have hRc : RicciBoundedBelow g (((Module.finrank ℝ (Euc n) - 1 : ℕ) : ℝ) * (-1)) := by
    simpa using hRic
  have hh := exceptional_cone_scales_card_le_of_volume_rigidity g hg (κ := 1) (ε := ε)
    (by norm_num) hv hRc p hvp hx hγ hγ1.le ha (D := 1) zero_lt_one hL hδ (by
      simp only [one_mul]
      linarith [(mul_le_mul_of_nonneg_left haL hLp.le).trans_eq (mul_inv_cancel₀ hLp.ne')]) m hm
  have htest (i : ℕ) := hrig M g hg hRic p hvp x hx (s i) (hs i)
    ((show (s i : ℝ) ≤ a from hsa i).trans hat)
  have hbound : (exceptionalScales (fun y i => HasBasedConeChart 0 ε (s i) y) (K + 1) x).card
      ≤ K := by
      simpa only [one_mul, finrank_euclideanSpace_fin] using hh
        (fun i => by simpa only [one_mul] using htest i) (K + 1)
  have hex : ∃ i ≤ K, HasBasedConeChart 0 ε (s i) x := by
    by_contra! h
    have he : exceptionalScales (fun y i => HasBasedConeChart 0 ε (s i) y) (K + 1) x =
        Finset.range (K + 1) := by
      ext i
      simp only [mem_exceptionalScales, Finset.mem_range, and_iff_left_iff_imp]
      exact fun hi => h i (by omega)
    rw [he, Finset.card_range] at hbound
    omega
  obtain ⟨i, hi, hgood⟩ := hex
  exact ⟨s i, geometricRadius_antitone a hγ1.le hi,
    (hsa i).trans (show a ≤ 1 from show (a : ℝ) ≤ 1 from min_le_left ..), hgood⟩

end DifferentialGeometry
