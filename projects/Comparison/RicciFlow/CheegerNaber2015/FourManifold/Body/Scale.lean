/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.GoodAnnuli.SharpTube
import RicciFlow.CheegerNaber2015.FourManifold.GoodScales.Cover

/-! Uniformly bounded dyadic indices for original good-scale body centers. -/
noncomputable section
open Set Metric Manifold MeasureTheory
open scoped ContDiff Manifold ENNReal NNReal
namespace DifferentialGeometry.FourManifold
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
  Geometry.Curvature Tensor0SBundle Integral.Measure HarmonicRadius VolumeScales
local notation "E" => EuclideanSpace ℝ (Fin 4)

/-- Every point has a dyadic scale above one common positive floor, at which the original
volume drop is small and the entire neighboring annulus is harmonically regular. -/
theorem exists_good_body_scale {v δ : ℝ} (hv : 0 < v) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∃ (N : ℕ) (c : ℝ), 0 < c ∧
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 4) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 4) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 4) M) (_hg : RiemannianMetricComplete g) (p : M),
      (∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ 3 * δ) →
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      v ≤ (riemannianVolumeMeasure (𝓡 4) M g).real (riemannianBallOf g p 1) →
      ∀ x ∈ riemannianBallOf g p 1, ∃ i ≤ N,
        annularVolumeDrop g δ x (dyadicRadius i) < δ ∧ ∀ y : M,
        dyadicRadius i / 2 ≤ (riemannianEDistOf g y x).toReal →
        (riemannianEDistOf g y x).toReal ≤ 2 * dyadicRadius i →
        ENNReal.ofReal (c * dyadicRadius i) ≤ ellipticHarmonicRadius g (1/2) 2 y := by
  obtain ⟨L, η, t, c, hL, hη, ht, hc, H⟩ := exists_ellipticHarmonicRadius_bound_on_pinched_annuli hv
  let A := max 4 L
  let b := min δ η
  have hA : 1 ≤ A := hL.trans (le_max_right ..)
  have hb : 0 < b := lt_min hδ hη
  obtain ⟨j, hjt, hjL⟩ := exists_dyadic_window_start hA ht
  obtain ⟨m, hm⟩ := exists_volume_window_length (γ := (1/2 : ℝ≥0)) (by norm_num) hA
  have hm' : dyadicRadius m * A ≤ A⁻¹ := by simpa [dyadicRadius] using hm
  let V := Real.log (modelVolume (-1) 4 2 / v)
  let N := j + ⌊(m : ℝ)*V/b⌋₊
  let K : ℕ := 2 + ⌊4 * Real.log (euclideanUnitBallVolume 4 * 3 ^ 4 *
    Real.exp (Real.sqrt δ * 9) / v) / δ⌋₊
  refine ⟨N+K, c, hc, ?_⟩
  intro M _ _ _ _ _ _ _ g hg p hRic
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro hvol x hx
  have hRic₁ (z : M) := (hRic z).trans (show 3 * δ ≤ 3 by linarith)
  let P : ℝ → ℝ := logVolumeRatio g 1 x
  let Bad := {i : ℕ | i < j ∨ b ≤ P (A * dyadicRadius i) - P (dyadicRadius i / A)}
  have hl : RicciBoundedBelow g (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-1)) := by
    simpa using ricciBoundedBelow_of_metricRicci_norm_le g 3 hRic₁
  have hmono : MonotoneOn P (Ioi 0) := logVolumeRatio_monotoneOn g hg zero_le_one hl x
  have hbudget : Bad.encard ≤ N := by
    apply encard_wide_dyadic_windows P hmono (fun s hs => logVolumeRatio_nonneg g hg
      zero_le_one hl x hs) hA hb _ j m hjL hm'
    simpa [V,P] using logVolumeRatio_le_log_model_div_noncollapse g hg zero_le_one hv hl p hvol hx
      zero_lt_one (by norm_num : (1 : ℝ) ≤ 2)
  have hδR : RicciBoundedBelow g (-3 * δ) := by
    simpa only [neg_mul] using ricciBoundedBelow_of_metricRicci_norm_le g (3 * δ) hRic
  have hx₂ : x ∈ riemannianBallOf g p 2 := (show riemannianEDistOf g p x < ENNReal.ofReal 1
    from hx).trans_le (ENNReal.ofReal_le_ofReal (by norm_num))
  have hδB : (badVolumeScales g δ x).encard ≤ K :=
    encard_badVolumeScales_le g hg (by simp) hv hδ hδR p hvol hx₂
  have htot : (Bad ∪ badVolumeScales g δ x).encard ≤ (↑(N + K) : ℕ∞) := by
    rw [Nat.cast_add]
    exact (encard_union_le _ _).trans (add_le_add hbudget hδB)
  obtain ⟨i, _, hi, hboth⟩ := exists_index_outside_of_encard_le htot 0
  have hout : i ∉ Bad := fun hi => hboth (Or.inl hi)
  have hgood : annularVolumeDrop g δ x (dyadicRadius i) < δ :=
    lt_of_not_ge fun h => hboth (Or.inr h)
  change ¬ (i < j ∨ b ≤ P (A * dyadicRadius i) - P (dyadicRadius i / A)) at hout
  let r := dyadicRadius i
  have hr : 0 < r := dyadicRadius_pos i
  have hsmall : P (A*r) - P (r/A) < b := lt_of_not_ge fun h => hout (Or.inr h)
  have hsub (B : ℝ) (hB : 1 ≤ B) (hBA : B ≤ A) : P (B*r) - P (r/B) < b := by
    have hB' : 0 < B := zero_lt_one.trans_le hB
    have hA' : 0 < A := zero_lt_one.trans_le hA
    exact (sub_le_sub (hmono (mul_pos hB' hr) (mul_pos hA' hr) (by gcongr))
      (hmono (div_pos hr hA') (div_pos hr hB') (by gcongr))).trans_lt hsmall
  refine ⟨i, by simpa using hi, hgood, ?_⟩
  exact H M g hg hRic₁ p hvol x hx r hr ((dyadicRadius_antitone
      (le_of_not_gt fun h => hout (Or.inl h))).trans hjt)
      ((hsub L hL (le_max_right ..)).le.trans (min_le_right ..))

end DifferentialGeometry.FourManifold
