/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.Body.Scale

/-! Simultaneous pinching at the analytic and the original comparison curvatures. -/
noncomputable section
open Set Metric Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal
namespace DifferentialGeometry.FourManifold
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
  Geometry.Curvature Tensor0SBundle Integral.Measure VolumeScales
local notation "E" => EuclideanSpace ℝ (Fin 4)

/-- At a uniformly bounded dyadic index the two genuine normalized volume profiles, at
curvature parameters one and δ, are simultaneously pinched on a prescribed wide window. -/
theorem exists_uniform_simultaneous_volume_window {v δ A t η : ℝ} (hv : 0 < v)
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hA : 1 ≤ A) (ht : 0 < t) (hη : 0 < η) :
    ∃ N : ℕ, ∀ (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 4) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 4) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 4) M) (_hg : RiemannianMetricComplete g) (p : M),
      (∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ 3 * δ) →
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      v ≤ (riemannianVolumeMeasure (𝓡 4) M g).real (riemannianBallOf g p 1) →
      ∀ x ∈ riemannianBallOf g p 1, ∃ i ≤ N, dyadicRadius i ≤ t ∧
        ∀ k ∈ ({1, δ} : Set ℝ), ∀ a b : ℝ, dyadicRadius i / A ≤ a → b ≤ A * dyadicRadius i →
          a ≤ b → logVolumeRatio g k x b - logVolumeRatio g k x a < η := by
  obtain ⟨j,hjt,hjL⟩ := exists_dyadic_window_start hA ht
  obtain ⟨m,hm⟩ := exists_volume_window_length (γ := (1 / 2 : ℝ≥0)) (by norm_num) hA
  have hm' : dyadicRadius m * A ≤ A⁻¹ := by simpa [dyadicRadius] using hm
  let K (k : ℝ) := j + ⌊(m : ℝ) * Real.log (modelVolume (-k) 4 2 / v) / η⌋₊
  refine ⟨K 1 + K δ, ?_⟩
  intro M _ _ _ _ _ _ _ g hg p hRic
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro hvol x hx
  let P (k : ℝ) := logVolumeRatio g k x
  let Bad (k : ℝ) := {i : ℕ | i < j ∨ η ≤ P k (A*dyadicRadius i) - P k (dyadicRadius i/A)}
  have H (k : ℝ) (hk : k ∈ ({1, δ} : Set ℝ)) :
      0 ≤ k ∧ RicciBoundedBelow g (((Module.finrank ℝ E-1 : ℕ) : ℝ)*(-k)) := by
    rcases hk with h | h
    · subst k
      refine ⟨zero_le_one, ?_⟩
      simpa using ricciBoundedBelow_of_metricRicci_norm_le g 3 (fun z => (hRic z).trans
        (show 3*δ ≤ 3 by linarith))
    · obtain rfl : k = δ := h
      refine ⟨hδ, ?_⟩
      simpa [mul_neg] using ricciBoundedBelow_of_metricRicci_norm_le g (3 * k) hRic
  have hb (k : ℝ) (hk : k ∈ ({1, δ} : Set ℝ)) : (Bad k).encard ≤ K k := by
    obtain ⟨hk₀,hR⟩ := H k hk
    apply encard_wide_dyadic_windows (P k) (logVolumeRatio_monotoneOn g hg hk₀ hR x)
      (fun s hs => logVolumeRatio_nonneg g hg hk₀ hR x hs) hA hη _ j m hjL hm'
    simpa only [finrank_euclideanSpace_fin] using
      logVolumeRatio_le_log_model_div_noncollapse g hg hk₀ hv hR p hvol hx zero_lt_one
        (by norm_num : (1 : ℝ) ≤ 2)
  have htot : (Bad 1 ∪ Bad δ).encard ≤ (↑(K 1 + K δ) : ℕ∞) := by
    rw [Nat.cast_add]
    exact (encard_union_le _ _).trans (add_le_add (hb 1 (by simp)) (hb δ (by simp)))
  obtain ⟨i,_,hi,hout⟩ := exists_index_outside_of_encard_le htot 0
  have hj : j ≤ i := le_of_not_gt fun h => hout (Or.inl (Or.inl h))
  refine ⟨i,by simpa using hi,(dyadicRadius_antitone hj).trans hjt,?_⟩
  intro k hk a b ha hb hab
  obtain ⟨hk₀,hR⟩ := H k hk
  have hnot : i ∉ Bad k := by
    rcases hk with h | h
    · subst k; exact fun h => hout (Or.inl h)
    · obtain rfl : k = δ := h; exact fun h => hout (Or.inr h)
  have hpos := div_pos (dyadicRadius_pos i) (zero_lt_one.trans_le hA)
  have mono := logVolumeRatio_monotoneOn g hg hk₀ hR x
  exact (sub_le_sub (mono ((hpos.trans_le ha).trans_le hab) (mul_pos (zero_lt_one.trans_le hA)
    (dyadicRadius_pos i)) hb) (mono hpos (hpos.trans_le ha) ha)).trans_lt
    (lt_of_not_ge fun h => hnot (Or.inr h))

end DifferentialGeometry.FourManifold
