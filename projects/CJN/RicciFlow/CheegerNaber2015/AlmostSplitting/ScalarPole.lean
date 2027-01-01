/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.PoleEnergy
import RicciFlow.CheegerNaber2015.Splitting.Centering
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Elliptic.HarmonicCentering
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.LocalVolumeRatio

/-!
# A scalar splitting coordinate from remote opposite poles

The actual harmonic distance replacement has small Dirichlet error relative
to the unit distance gradient, small interior Hessian, and sharp interior
gradient. These estimates give the squared Gram and Hessian bounds in
Definition 1.20 on the original ball after one relative volume comparison.
-/

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff ENNReal ProbabilityTheory

namespace DifferentialGeometry

open Geometry.Operator Geometry.Connection Geometry.Riemannian Integral.Measure
  Geometry.Riemannian.VolumeComparison Geometry.Riemannian.BonnetMyers Tensor0SBundle

universe u
local notation "Euc" n => EuclideanSpace ℝ (Fin n)
local notation "Eucl" n => 𝓘(ℝ, EuclideanSpace ℝ (Fin n))

/-- Opposite remote poles with small center excess produce a centered
one-component ε-splitting. The chosen coordinate remains smooth harmonic
and approximates the first normalized distance to within ζ on B_{4r}. -/
theorem exists_scalar_splitting_of_remote_poles (n : ℕ) (hn : 2 ≤ n) {r ε ζ : ℝ}
    (hr : 0 < r) (hε : 0 < ε) (hζ : 0 < ζ) :
    ∃ t L : ℝ, 0 < t ∧ 0 < L ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (Eucl n) ∞ M]
      [T2Space M] [T2Space (TangentBundle (Eucl n) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (Eucl n) M) (_ : RiemannianMetricComplete g) (p a b : M),
      RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ) * t) →
      L ≤ (riemannianEDistOf g p a).toReal → L ≤ (riemannianEDistOf g p b).toReal →
      (riemannianEDistOf g a p).toReal + (riemannianEDistOf g b p).toReal -
        (riemannianEDistOf g a b).toReal ≤ t →
      ∃ h : M → ℝ, h p = 0 ∧ IsComponentSplittingOnBall g (fun _ : Fin 1 => h) p r ε ∧
        ContMDiffOn (Eucl n) 𝓘(ℝ, ℝ) ∞ h (riemannianBallOf g p (4 * r)) ∧
        (∀ x ∈ riemannianBallOf g p (4 * r), laplacian (LeviCivita g) g h x = 0) ∧
        ∀ x ∈ riemannianBallOf g p (4 * r), |h x - ((riemannianEDistOf g a x).toReal -
          (riemannianEDistOf g a p).toReal)| ≤ ζ := by
  let I := Eucl n
  have hn' : Module.finrank ℝ (Euc n) = n := by simp
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by omega⟩
  let R := 4 * r
  have hR : 0 < R := by dsimp [R]; positivity
  let V := hyperbolicRadialVolume 1 (n - 1)
  let D := V R / V r
  have hD : 0 < D := div_pos (hyperbolicRadialVolume_pos (by norm_num) hR)
    (hyperbolicRadialVolume_pos (by norm_num) hr)
  let ξ := min ε (min 1 (min (ε ^ 2 / (20 * (D + 1))) (ζ / (2 * R))))
  have hξ : 0 < ξ := lt_min hε (lt_min zero_lt_one (lt_min (by positivity) (by positivity)))
  have hξε : ξ ≤ ε := min_le_left _ _
  have hrest := min_le_right ε (min 1 (min (ε ^ 2 / (20 * (D + 1))) (ζ / (2 * R))))
  have hξ1 : ξ ≤ 1 := hrest.trans (min_le_left _ _)
  have hξa := hrest.trans (min_le_right _ _)
  have hbudget := (le_div_iff₀ (by positivity : 0 < 20 * (D + 1))).mp
    (hξa.trans (min_le_left _ _))
  have hclose := (le_div_iff₀ (by positivity : 0 < 2 * R)).mp (hξa.trans (min_le_right _ _))
  change ξ * (20 * (D + 1)) ≤ ε ^ 2 at hbudget
  change ξ * (2 * R) ≤ ζ at hclose
  have h9 : 9 * ξ * D < ε ^ 2 := by nlinarith [mul_pos hD hξ]
  have hHD : ξ * D < ε ^ 2 := by nlinarith [mul_pos hD hξ]
  obtain ⟨τ, hτ, ℓ, hℓ, hsharp⟩ := exists_harmonic_distance_sharp_approximation_constants.{0, 0, u}
    n hn hξ
  let t := min 1 (min (τ / R ^ 2) (τ * R))
  let L := max (ℓ * R) (R + 1)
  have ht : 0 < t := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hL : 0 < L := (mul_pos hℓ hR).trans_le (le_max_left _ _)
  have ht1 : t ≤ 1 := min_le_left _ _
  have htτ : t ≤ τ / R ^ 2 := (min_le_right _ _).trans (min_le_left _ _)
  have htR : t ≤ τ * R := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨t, L, ht, hL, ?_⟩
  intro M _ _ _ _ _ _ _ g hg p a b hRic ha hb hex
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let μ := riemannianVolumeMeasure I M g
  let A := riemannianBallOf g p r
  let T := riemannianBallOf g p R
  let B := riemannianBallOf g p (R / 2)
  let K := riemannianClosedBallOf g p (R / 2)
  let m := ((n - 1 : ℕ) : ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hRic' {e : ℝ} (he : t ≤ e) (U : Set M) : ricciBoundedBelowOn g U (-m * e) :=
    fun x _ v => (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonpos_left he (neg_nonpos.mpr hm))
      (metric_inner_self_nonneg g x v)).trans (hRic x v)
  have hweak : ricciBoundedBelowOn g T (((Module.finrank ℝ (Euc n) - 1 : ℕ) : ℝ) *
      (-((1 : ℝ) ^ 2))) := by simpa [hn', m] using hRic' ht1 T
  have hsRic : ricciBoundedBelowOn g (riemannianBallOf g p (2 * ℓ * R)) (m * (-τ) / R ^ 2) := by
    simpa only [mul_div_assoc, neg_div, mul_neg, neg_mul] using
      hRic' htτ (riemannianBallOf g p (2 * ℓ * R))
  let f (x : M) := (riemannianEDistOf g a x).toReal - (riemannianEDistOf g a p).toReal
  obtain ⟨_, _, _, _, w, _, _, _, _, _, hws, _, hwh, hwf, hEi, hE, hHi, hH, hG⟩ :=
    hsharp (Euc n) hn' (Euc n) I M g hg p a b R hR hsRic
      ((le_max_left _ _).trans ha) ((le_max_left _ _).trans hb) (hex.trans htR)
  have hTopen : IsOpen T := isOpen_lt (continuous_riemannianEDist g p) continuous_const
  have hAopen : IsOpen A := isOpen_lt (continuous_riemannianEDist g p) continuous_const
  have hrR : r ≤ R := by dsimp [R]; linarith
  have hrhalf : r ≤ R / 2 := by dsimp [R]; linarith
  have hAT : A ⊆ T := riemannianBallOf_mono g p hrR
  have hAK : A ⊆ K := fun x hx => (show riemannianEDistOf g p x < ENNReal.ofReal r from hx).le.trans
    (ENNReal.ofReal_le_ofReal hrhalf)
  have hBT : B ⊆ T := riemannianBallOf_mono g p (by linarith)
  obtain ⟨hA0, hAfin⟩ := riemannianBall_volume_ne_zero_ne_top g hg p hr
  obtain ⟨hT0, hTfin⟩ := riemannianBall_volume_ne_zero_ne_top g hg p hR
  obtain ⟨hB0, hBfin⟩ := riemannianBall_volume_ne_zero_ne_top g hg p (half_pos hR)
  have hmass : μ T ≤ ENNReal.ofReal D * μ A := by
    simpa only [D, V, hn'] using riemannianBallOf_volume_le_hyperbolic_ratio g hg p
      (by norm_num : (0 : ℝ) ≤ 1) hr hrR hweak
  have hμT : 0 < μ.real T := ENNReal.toReal_pos hT0 hTfin
  have hμB : 0 < μ.real B := ENNReal.toReal_pos hB0 hBfin
  let err (x : M) := g.inner x (gradFun g w x - gradFun g f x) (gradFun g w x - gradFun g f x)
  let H (x : M) := normSq0S g x 2 (hessTensorAt g w x)
  have hEe : (∫⁻ x in T, ENNReal.ofReal (err x) ∂μ) ≤ ENNReal.ofReal ξ * μ T :=
    setLIntegral_ofReal_le_of_setIntegral_le_mass hξ.le hTfin hEi
      (Eventually.of_forall fun x => metric_inner_self_nonneg g x _) ((div_le_iff₀ hμT).mp hE)
  have hu : ∀ᵐ x ∂μ.restrict A, normGradSqFun g f x = 1 := by
    apply ae_normalized_distance_gradient_unit g hg a
    intro x hx hxa
    obtain rfl : x = a := hxa
    have hpx := ENNReal.toReal_lt_of_lt_ofReal hx
    have hL' := (le_max_right (ℓ * R) (R + 1)).trans ha
    linarith
  have hgA (x) (hx : x ∈ A) : normGradSqFun g w x ≤ 1 + ξ := by
    apply hG
    simpa only [R, mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0)] using hx
  have hdiag : (∫⁻ x in A, ENNReal.ofReal ((normGradSqFun g w x - 1) ^ 2) ∂μ) ≤
      ENNReal.ofReal (9 * ξ) * μ T := by
    calc
      _ ≤ ∫⁻ x in A, ENNReal.ofReal 9 * ENNReal.ofReal (err x) ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := μ) hAopen.measurableSet, hu] with x hx hx1
        rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 9)]
        exact ENNReal.ofReal_le_ofReal (sq_metric_norm_error_le_nine_mul g x _ _
          ((hgA x hx).trans (by linarith)) hx1)
      _ ≤ ENNReal.ofReal 9 * (ENNReal.ofReal ξ * μ T) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul' le_rfl ((lintegral_mono_set hAT).trans hEe)
      _ = _ := by rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 9), mul_assoc]
  have hscaled : ENNReal.ofReal (r ^ 2) * (∫⁻ x in A, ENNReal.ofReal (H x) ∂μ) ≤
      ENNReal.ofReal ξ * μ T := by
    have hBmass : μ.real B ≤ μ.real T := ENNReal.toReal_mono hTfin (measure_mono hBT)
    have hsum : R ^ 2 * (∫ x in K, H x ∂μ) ≤ ξ * μ.real T :=
      ((div_le_iff₀ hμB).mp hH).trans (mul_le_mul_of_nonneg_left hBmass hξ.le)
    calc
      _ ≤ ENNReal.ofReal (R ^ 2) * (∫⁻ x in K, ENNReal.ofReal (H x) ∂μ) :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal ((sq_le_sq₀ hr.le hR.le).mpr hrR))
          (lintegral_mono_set hAK)
      _ = ENNReal.ofReal (R ^ 2 * (∫ x in K, H x ∂μ)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hHi
          (Eventually.of_forall fun x => normSq0S_nonneg g x 2 _), ENNReal.ofReal_mul (sq_nonneg _)]
      _ ≤ _ := by
        simpa only [ENNReal.ofReal_mul hξ.le, measureReal_def,
          ENNReal.ofReal_toReal (show μ T ≠ ⊤ from hTfin)]
          using ENNReal.ofReal_le_ofReal hsum
  have hs : IsComponentSplittingOnBall g (fun _ : Fin 1 => w) p r ε := by
    refine ⟨hr, hε, hA0, hAfin, fun _ => hws.mono hAT, fun _ x hx => hwh x (hAT hx), ?_, ?_, ?_⟩
    · intro _ x hx
      apply (Real.sqrt_le_iff).mpr ⟨by linarith, ?_⟩
      exact (hgA x hx).trans (by nlinarith [sq_nonneg ε])
    · intro i j
      rw [ite_eq_left (Subsingleton.elim i j)]
      apply (lintegral_cond_le_of_mass_bound hA0 hAfin hmass hdiag).trans_lt
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 9 * ξ)]
      exact (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hε)).mpr h9
    · intro _
      apply (mul_lintegral_cond_le_of_mass_bound hA0 hAfin hmass hscaled).trans_lt
      rw [← ENNReal.ofReal_mul hξ.le]
      exact (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hε)).mpr hHD
  obtain ⟨hsm, hdv⟩ := contMDiffOn_centered_energy_laplacian g hTopen hws (w p)
  refine ⟨fun x => w x - w p, sub_self _, hs.centered.1, hsm,
    fun x hx => (hdv x hx).2.trans (hwh x hx), ?_⟩
  intro x hx
  have hp : p ∈ T := by
    change riemannianEDistOf g p p < ENNReal.ofReal R
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hR
  have hw0 := hwf p hp
  simp only [sub_self, sub_zero] at hw0
  have hwx := abs_le.mp (hwf x hx)
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hw0).2], by linarith [(abs_le.mp hw0).1]⟩

end DifferentialGeometry
