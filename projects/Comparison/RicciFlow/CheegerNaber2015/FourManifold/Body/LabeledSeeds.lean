/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.Body.WideSelection
import RicciFlow.CheegerNaber2015.FourManifold.VolumeGap.MeasuredModels

/-! Original dyadic body seeds with a single group for the marked geometry and the volume. -/
noncomputable section
open Set Metric Manifold MeasureTheory
open scoped ContDiff Manifold NNReal ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison Geometry.Curvature Tensor0SBundle Integral.Measure
  VolumeScales HarmonicRadius
local notation "E" => EuclideanSpace ℝ (Fin 4)
private local instance : Fact (Module.finrank ℝ E = 3+1) := ⟨by simp⟩

/-- At each original point a uniformly bounded index admits a single marked quotient model,
a nearby admissible starting index for the terminal-center search, and a regular annulus. -/
theorem exists_labeled_body_seeds {v δ : ℝ} (hv : 0 < v) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∃ (models : Finset (RoundSphereQuotient.{0,0} E 3)) (N : ℕ) (c : ℝ), 0 < c ∧
    (∀ Q ∈ models, (Nat.card Q.Γ : ℝ) * (Real.exp (-6) / 4^4 * v) ≤
      euclideanUnitBallVolume 4) ∧
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 4) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 4) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 4) M) (hg : RiemannianMetricComplete g) (p : M),
      (∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ 3 * δ) →
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      v ≤ (riemannianVolumeMeasure (𝓡 4) M g).real (riemannianBallOf g p 1) →
      ∀ x ∈ riemannianBallOf g p 1, ∃ i ≤ N, ∃ j : ℕ, ∃ Q ∈ models,
        let s := dyadicRadius i
        s ≤ δ / 1024 ∧ 4 * dyadicRadius j ≤ δ / 256 * s ∧
        logVolumeRatio g δ x (4*s) - logVolumeRatio g δ x (s/4) < δ / 8 ∧
        HasRoundQuotientApproximation (scaleMetric (s⁻¹^2)
          (sq_pos_of_pos (inv_pos.mpr (dyadicRadius_pos i))) g) (hg.scaleMetric _ _) x Q 2 (δ / 8) ∧
        |logVolumeRatio g δ x s - Real.log (Nat.card Q.Γ)| < δ / 8 ∧
        Real.log (Nat.card Q.Γ) - δ ≤ logVolumeRatio g δ x (dyadicRadius j / 4) ∧
        ∀ y : M, s / 2 ≤ (riemannianEDistOf g y x).toReal →
          (riemannianEDistOf g y x).toReal ≤ 2 * s →
          ENNReal.ofReal (c*s) ≤ ellipticHarmonicRadius g (1/2) 2 y := by
  obtain ⟨models,horders,Hmodels⟩ := exists_finite_measured_quotient_approximations hv
  obtain ⟨B,e,u,hB,he,hu,HB⟩ := Hmodels δ hδ.le 2 (by norm_num) (δ / 8) (by positivity)
  obtain ⟨C,f,w,c,hC,hf,hw,hc,HC⟩ := exists_ellipticHarmonicRadius_bound_on_pinched_annuli hv
  obtain ⟨l,hl,_⟩ := exists_dyadic_window_start (L := 1) le_rfl (t := δ / 1024) (by positivity)
  let b := dyadicRadius l
  have hb : 0 < b := dyadicRadius_pos l
  have hb₁ : b ≤ 1 := dyadicRadius_antitone (Nat.zero_le l)
  let A := max (4/b) (max B C)
  have hBA : B ≤ A := (le_max_left ..).trans (le_max_right ..)
  have hCA : C ≤ A := (le_max_right ..).trans (le_max_right ..)
  have hA : 1 ≤ A := hB.trans hBA
  have hA₀ := zero_lt_one.trans_le hA
  have hbA : 4 ≤ A*b := (div_le_iff₀ hb).mp (le_max_left ..)
  have h4 : 4 ≤ A := by nlinarith [mul_le_mul_of_nonneg_left hb₁ hA₀.le]
  let t := min (δ / 1024) (min u w)
  let η := min (δ / 8) (min e f)
  have hη : 0 < η := lt_min (by positivity) (lt_min he hf)
  obtain ⟨N,H⟩ := exists_uniform_simultaneous_volume_window hv hδ.le hδ₁ hA
    (show 0 < t from lt_min (by positivity) (lt_min hu hw)) hη
  refine ⟨models,N,c,hc,horders,?_⟩
  intro M _ _ _ _ _ _ _ g hg p hRic
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro hvp x hx
  obtain ⟨i,hi,ht,HP⟩ := H M g hg p hRic hvp x hx
  let s := dyadicRadius i
  have hs : 0 < s := dyadicRadius_pos i
  have hsmall (L : ℝ) (hL : 1 ≤ L) (hLA : L ≤ A) :
      logVolumeRatio g 1 x (L*s) - logVolumeRatio g 1 x (s/L) < η :=
    HP 1 (by simp) _ _ (by gcongr) (by gcongr) (by
      have h := (div_le_iff₀ (zero_lt_one.trans_le hL)).mpr
        (show s ≤ s*L by nlinarith [mul_le_mul_of_nonneg_left hL hs.le])
      exact h.trans (by nlinarith [mul_le_mul_of_nonneg_right hL hs.le]))
  have hRic₁ (z : M) := (hRic z).trans (show 3*δ ≤ 3 by linarith)
  obtain ⟨Q,hQ,happrox,hlog⟩ := HB M g hg hRic₁ p hvp x hx s hs
    (ht.trans ((min_le_right ..).trans (min_le_left ..)))
    ((hsmall B hB hBA).le.trans ((min_le_right ..).trans (min_le_left ..)))
  have hAnn := HC M g hg hRic₁ p hvp x hx s hs
    (ht.trans ((min_le_right ..).trans (min_le_right ..)))
    ((hsmall C hC hCA).le.trans ((min_le_right ..).trans (min_le_right ..)))
  have hj : dyadicRadius (i+l) = s*b := by simp only [dyadicRadius,s,b,pow_add]
  have hstart := HP δ (by simp) (s*b/4) s
    ((div_le_iff₀ hA₀).mpr (by nlinarith [mul_le_mul_of_nonneg_left hbA hs.le]))
    (by nlinarith [mul_le_mul_of_nonneg_right hA hs.le])
    (by nlinarith [mul_le_mul_of_nonneg_left hb₁ hs.le])
  have hfour := HP δ (by simp) (s/4) (4*s) (by gcongr) (by gcongr) (by linarith)
  refine ⟨i,hi,i+l,Q,hQ, ht.trans (min_le_left ..), ?_,
    hfour.trans_le (min_le_left ..), happrox, hlog, ?_, hAnn⟩
  · rw [hj]
    have hbl : b ≤ δ / 1024 := hl
    nlinarith [mul_le_mul_of_nonneg_left hbl hs.le]
  · rw [hj]
    have h₁ := (abs_lt.mp hlog).1
    have h₂ := hstart.trans_le (min_le_left (δ / 8) (min e f))
    linarith
end DifferentialGeometry.FourManifold
