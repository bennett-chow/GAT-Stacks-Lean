/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.VolumeGap.Quantization
import RicciFlow.CheegerNaber2015.FourManifold.GoodAnnuli.WindowCount
import RicciFlow.CheegerNaber2015.FourManifold.GoodScales.Window

/-! Lemma 8.53. A dyadic volume drop across the next integer group order. -/
noncomputable section
open Set Metric Manifold Filter MeasureTheory
open scoped ContDiff Manifold ENNReal Topology NNReal
namespace DifferentialGeometry.FourManifold
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
  Geometry.Curvature Tensor0SBundle Integral.Measure VolumeScales
local notation "E" => EuclideanSpace ℝ (Fin 4)

/-- An integer detected by a log-volume measurement below the `N` threshold has order at most
`N-1`. This comparison is uniform in `N` and uses the same error on both sides. -/
theorem log_gap_of_integer_approximation {m N : ℕ} (hm : 0 < m) {V W δ : ℝ} (hδ : 0 < δ)
    (hV : 0 ≤ V) (hVW : W ≤ V) (hN : V < Real.log N - δ) (hW : |W - Real.log m| < δ) :
    W < Real.log (N - 1 : ℕ) + δ := by
  have hNp : 0 < N := by
    by_contra! h
    have he : N = 0 := by omega
    simp [he] at hN
    linarith
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hNm' : 0 < (N : ℝ) := by exact_mod_cast hNp
  have hlog : Real.log m < Real.log N := by linarith [(abs_lt.mp hW).1]
  have hmN : m < N := by exact_mod_cast (Real.log_lt_log_iff hm' hNm').mp hlog
  have horder : (m : ℝ) ≤ (↑(N-1 : ℕ) : ℝ) := by exact_mod_cast (show m ≤ N-1 by omega)
  linarith [Real.log_le_log hm' horder, (abs_lt.mp hW).2]

/-- The finite-scale group order gap for original complete four-manifolds, reduced to unit
volume convergence at proper four-dimensional cone tips. The final dyadic index is common to
all centers, manifolds, and initial order thresholds. -/
theorem exists_uniform_volume_gap_of_cone_volumes (hQ : HasQuantizedFourConeVolumes)
    {v δ : ℝ} (hv : 0 < v) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∃ B : ℕ, ∀ (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 4) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 4) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 4) M) (_hg : RiemannianMetricComplete g) (p : M),
      (∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ 3 * δ) →
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      v ≤ (riemannianVolumeMeasure (𝓡 4) M g).real (riemannianBallOf g p 1) →
      ∀ x ∈ riemannianBallOf g p 1, ∀ N : ℕ,
      logVolumeRatio g δ x (dyadicRadius 1) < Real.log N - δ →
      logVolumeRatio g δ x (dyadicRadius B) < Real.log (N - 1 : ℕ) + δ := by
  obtain ⟨L,η,t,hL,hη,ht,H⟩ := exists_integer_volume_approximation hQ hv hδ hδ.le
  obtain ⟨j,hjt,hjL⟩ := exists_dyadic_window_start hL ht
  obtain ⟨m,hm⟩ := exists_volume_window_length (γ := (1/2 : ℝ≥0)) (by norm_num) hL
  have hm' : dyadicRadius m * L ≤ L⁻¹ := by simpa [dyadicRadius] using hm
  let V := Real.log (modelVolume (-1) 4 2 / v)
  let K : ℕ := j + ⌊(m : ℝ)*V/η⌋₊
  refine ⟨1+K, ?_⟩
  intro M _ _ _ _ _ _ _ g hg p hRic
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro hvol x hx N hN
  have hR (z : M) := (hRic z).trans (show 3*δ ≤ 3 by linarith)
  let P := logVolumeRatio g 1 x
  let Bad := {i : ℕ | i < j ∨ η ≤ P (L*dyadicRadius i) - P (dyadicRadius i/L)}
  have hl : RicciBoundedBelow g (((Module.finrank ℝ E-1 : ℕ) : ℝ)*(-1)) := by
    simpa using ricciBoundedBelow_of_metricRicci_norm_le g 3 hR
  have hb : Bad.encard ≤ K := by
    apply encard_wide_dyadic_windows P (logVolumeRatio_monotoneOn g hg zero_le_one hl x)
      (fun s hs => logVolumeRatio_nonneg g hg zero_le_one hl x hs) hL hη _ j m hjL hm'
    simpa [V] using logVolumeRatio_le_log_model_div_noncollapse g hg zero_le_one hv hl p hvol hx
      zero_lt_one (by norm_num : (1 : ℝ) ≤ 2)
  obtain ⟨i, h₁, hi, hout⟩ := exists_index_outside_of_encard_le hb 1
  have hij : j ≤ i := le_of_not_gt fun h => hout (Or.inl h)
  have hpin : P (L*dyadicRadius i) - P (dyadicRadius i/L) ≤ η :=
    (lt_of_not_ge fun h => hout (Or.inr h)).le
  obtain ⟨m',hm',happrox⟩ := H M g hg hR p hvol x hx _ (dyadicRadius_pos i)
    ((dyadicRadius_antitone hij).trans hjt) hpin
  have hl' : RicciBoundedBelow g (((Module.finrank ℝ E-1 : ℕ) : ℝ)*(-δ)) := by
    simpa [mul_neg] using ricciBoundedBelow_of_metricRicci_norm_le g (3*δ) hRic
  have hmono := logVolumeRatio_monotoneOn g hg hδ.le hl' x
  apply (hmono (dyadicRadius_pos _) (dyadicRadius_pos _) (dyadicRadius_antitone hi)).trans_lt
  exact log_gap_of_integer_approximation hm' hδ (logVolumeRatio_nonneg g hg hδ.le hl' x
    (dyadicRadius_pos _)) (hmono (dyadicRadius_pos _) (dyadicRadius_pos _)
      (dyadicRadius_antitone h₁)) hN happrox

end DifferentialGeometry.FourManifold
