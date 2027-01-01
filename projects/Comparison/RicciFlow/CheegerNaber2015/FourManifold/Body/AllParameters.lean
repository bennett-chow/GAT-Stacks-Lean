/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.Body.Rescaling

/-! Uniform labeled centers at every positive original Ricci comparison parameter. -/
noncomputable section
open Set Metric Manifold MeasureTheory
open scoped ContDiff Manifold NNReal ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison Geometry.Curvature Tensor0SBundle Integral.Measure
  VolumeScales HarmonicRadius
local notation "E" => EuclideanSpace ℝ (Fin 4)
private local instance : Fact (Module.finrank ℝ E = 3+1) := ⟨by simp⟩

/-- One initial dyadic change of scale works at every seed in the original unit ball.
The tolerance in (8.61) is the original δ even when the scaled Ricci bound is much smaller. -/
theorem exists_original_body_centers {v δ : ℝ} (hv : 0 < v) (hδ : 0 < δ) :
    ∃ (models : Finset (RoundSphereQuotient.{0,0} E 3)) (N : ℕ) (c : ℝ), 0 < c ∧
    (∀ Q ∈ models, (Nat.card Q.Γ : ℝ) * (Real.exp (-6) / 4^4 *
      (v / (3^4 * Real.exp (Real.sqrt δ * 9)))) ≤
      euclideanUnitBallVolume 4) ∧
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 4) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 4) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 4) M) (hg : RiemannianMetricComplete g) (p : M),
      (∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ 3 * δ) →
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      v ≤ (riemannianVolumeMeasure (𝓡 4) M g).real (riemannianBallOf g p 1) →
      ∀ a ∈ riemannianBallOf g p 1, ∃ i ≤ N, ∃ Q ∈ models, ∃ x : M,
        (riemannianEDistOf g x a).toReal ≤ dyadicRadius i / 8 ∧
        IsLabeledBodyCenter g hg δ x i Q ∧ ∀ y : M,
          dyadicRadius i / 2 ≤ (riemannianEDistOf g y a).toReal →
          (riemannianEDistOf g y a).toReal ≤ 2 * dyadicRadius i →
          ENNReal.ofReal (c * dyadicRadius i) ≤ ellipticHarmonicRadius g (1/2) 2 y := by
  obtain ⟨J,hb,_⟩ := exists_dyadic_window_start (L := 1) le_rfl
    (show 0 < 1/(δ+1) by positivity)
  let b := dyadicRadius J
  have hb₀ : 0 < b := dyadicRadius_pos J
  have hb₁ : b ≤ 1 := dyadicRadius_antitone (Nat.zero_le J)
  let k := b^2*δ
  have hk : 0 < k := by dsimp [k]; positivity
  have hbδ : b*(δ+1) ≤ 1 := (le_div_iff₀ (by positivity : 0 < δ+1)).mp hb
  have hkδ : k ≤ δ := mul_le_of_le_one_left hδ.le (pow_le_one₀ hb₀.le hb₁)
  have hk₁ : k ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hb₁ (mul_nonneg hb₀.le hδ.le)
    dsimp [k]; nlinarith only [h,hbδ,hb₀]
  let v' := v / (3^4*Real.exp (Real.sqrt δ*9))
  obtain ⟨models,N,c,hc,horders,H⟩ := exists_labeled_body_centers
    (show 0 < v' by dsimp [v']; positivity) hk hk₁ hkδ
  refine ⟨models,J+N,c,hc,horders,?_⟩
  intro M _ _ _ _ _ _ _ g hg p hRic
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro hvol a ha
  let G := scaleMetric (b⁻¹^2) (sq_pos_of_pos (inv_pos.mpr hb₀)) g
  let hG := hg.scaleMetric (b⁻¹^2) (sq_pos_of_pos (inv_pos.mpr hb₀))
  have hR : RicciBoundedBelow g (-3*δ) := by
    simpa only [neg_mul] using ricciBoundedBelow_of_metricRicci_norm_le g (3*δ) hRic
  have hRic' (z : M) : Real.sqrt (normSq0S G z 2 (metricRicciAt G z)) ≤ 3*k := by
    dsimp only [G,k]
    rw [metricRicci_norm_scale, inv_pow, inv_inv]
    convert mul_le_mul_of_nonneg_left (hRic z) (sq_nonneg b) using 1; ring
  have hVa : v' ≤ (riemannianVolumeMeasure (𝓡 4) M G).real (riemannianBallOf G a 1) := by
    have ha₂ : a ∈ riemannianBallOf g p 2 := (show riemannianEDistOf g p a < ENNReal.ofReal 1
      from ha).trans_le (ENNReal.ofReal_le_ofReal (by norm_num))
    have h := volume_real_recentered_four_lower g hg (by simp) hδ.le le_rfl hv hR p hvol ha₂
      hb₀ (by linarith)
    rw [volume_real_blowup_ball g a hb₀,mul_one,finrank_euclideanSpace_fin]
    apply le_trans _ (mul_le_mul_of_nonneg_left h (pow_nonneg (inv_nonneg.mpr hb₀.le) _))
    dsimp [v']; apply le_of_eq; field_simp
  have haa : a ∈ riemannianBallOf G a 1 := by
    change riemannianEDistOf G a a < ENNReal.ofReal 1
    rw [riemannianEDistOf_self]; exact ENNReal.ofReal_pos.mpr zero_lt_one
  obtain ⟨i,hi,Q,hQ,x,hx,hlabel,hAnn⟩ := H M G hG a hRic' hVa a haa
  have he : dyadicRadius (J+i) = b*dyadicRadius i := pow_add ..
  have hd (y z : M) : (riemannianEDistOf G y z).toReal = (riemannianEDistOf g y z).toReal/b := by
    rw [edistOf_scale,ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      Real.sqrt_sq (inv_nonneg.mpr hb₀.le), div_eq_inv_mul]
  refine ⟨J+i,Nat.add_le_add_left hi J,Q,hQ,x,?_,
    IsLabeledBodyCenter.of_blowup g hg J hδ.le hR x i Q hlabel,?_⟩
  · rw [hd,div_le_iff₀ hb₀] at hx
    rw [he]
    have h := mul_le_mul_of_nonneg_right hk₁ (dyadicRadius_pos i).le
    apply hx.trans
    nlinarith only [mul_le_mul_of_nonneg_right h hb₀.le,
      mul_pos hb₀ (dyadicRadius_pos i)]
  · intro y h₁ h₂
    rw [he] at h₁ h₂ ⊢
    have h₁' : dyadicRadius i / 2 ≤ (riemannianEDistOf G y a).toReal := by
      rw [hd,le_div_iff₀ hb₀]; linarith
    have h₂' : (riemannianEDistOf G y a).toReal ≤ 2 * dyadicRadius i := by
      rw [hd,div_le_iff₀ hb₀]; linarith
    have h := hAnn y h₁' h₂'
    rw [ellipticHarmonicRadius_scaleMetric _ _ _ _ (inv_pos.mpr hb₀)] at h
    have H := mul_le_mul' (le_refl (ENNReal.ofReal b)) h
    have hcancel : ENNReal.ofReal b * ENNReal.ofReal b⁻¹ = 1 := by
      rw [← ENNReal.ofReal_mul hb₀.le, mul_inv_cancel₀ hb₀.ne', ENNReal.ofReal_one]
    rw [← mul_assoc, hcancel, one_mul, ← ENNReal.ofReal_mul hb₀.le] at H
    convert H using 2; ring
end DifferentialGeometry.FourManifold
