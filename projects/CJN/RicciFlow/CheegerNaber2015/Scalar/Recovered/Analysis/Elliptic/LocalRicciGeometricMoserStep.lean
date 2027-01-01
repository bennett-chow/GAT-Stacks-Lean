/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Elliptic.RicciBallMoserStep
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Elliptic.LocalRicciGeometricSobolevGain
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Integration.NormalizedPowerMass

/-! The actual elliptic Moser recurrence for power masses on decreasing balls. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Operator Geometry.Connection Geometry.Curvature
  Tensor0SBundle Integral.Measure Integral.DivergenceTheorem Geometry.Riemannian.VolumeComparison
  Analysis Analysis.Parabolic.Moser
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Local Ricci geometry and the actual scalar subsolution equation give the
normalized nested-ball mass recurrence without a supplied Sobolev inequality. -/
theorem closedBall_geometric_normalized_moser_power_step
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {a b κ : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1 / 2) (hκ : 0 ≤ κ)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 2)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f (riemannianBallOf g o 2))
    (hpos : ∀ x ∈ riemannianBallOf g o 2, 0 < f x)
    (hsub : ∀ x ∈ riemannianBallOf g o 2, -κ * f x ≤ laplacian (LeviCivita g) g f x)
    (k : ℕ) :
    let V := (riemannianVolumeMeasure I M g).real (riemannianBallOf g o (1 / 2))
    let S := 2 * (localRicciSobolevBound (Module.finrank ℝ E) (1 / 60)) ^ 2
    let r := moserUpperTimeLevel a b
    let p := parabolicMoserExponent (Module.finrank ℝ E) 2
    let L := fun j => (∫ x in riemannianClosedBallOf g o (r j), f x ^ p j
      ∂riemannianVolumeMeasure I M g) / V
    L (k + 1) ≤ ((ricciMoserStepBound (Module.finrank ℝ E) a b κ S * 16 ^ k) * L k) ^
      parabolicMoserGain (Module.finrank ℝ E) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let μ := riemannianVolumeMeasure I M g
  let V := μ.real (riemannianBallOf g o (1 / 2))
  let S := 2 * (localRicciSobolevBound (Module.finrank ℝ E) (1 / 60)) ^ 2
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have hV : 0 < V := by
    have hh := riemannianBall_volume_ne_zero_ne_top g hg o (by norm_num : (0 : ℝ) < 1 / 2)
    exact ENNReal.toReal_pos hh.1 hh.2
  let r := moserUpperTimeLevel a b
  let p := parabolicMoserExponent (Module.finrank ℝ E) 2
  let χ := parabolicMoserGain (Module.finrank ℝ E)
  let L := fun j => ∫ x in riemannianClosedBallOf g o (r j), f x ^ p j ∂μ
  have hr0 (j : ℕ) : 0 ≤ r j := ha.trans (moserUpperTimeLevel_lt hab j).le
  have hr2 (j : ℕ) : r j < 2 := ((moserUpperTimeLevel_le hab j).trans hb).trans_lt (by norm_num)
  have hrlt : r (k + 1) < r k := moserUpperTimeLevel_succ_lt hab k
  have hχ : 1 < χ := one_lt_parabolicMoserGain _
  have hp (j : ℕ) : 2 ≤ p j := by
    have hh : (1 : ℝ) ≤ χ ^ j := one_le_pow₀ hχ.le
    dsimp only [p, parabolicMoserExponent]
    linarith only [hh]
  have hKU (j : ℕ) : riemannianClosedBallOf g o (r j) ⊆ riemannianBallOf g o 2 := by
    intro x hx
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff
      (by norm_num : (0 : ℝ) < 2)).mpr (hr2 j))
  have hLi (j : ℕ) := integrableOn_closedBall_rpow_of_local_positive
    g hg (by omega) o (hr2 j) hf hpos (p j)
  have hL0 (j : ℕ) : 0 ≤ L j := by
    apply setIntegral_nonneg (hg.closedEBall_isCompact o (r j)).measurableSet
    intro x hx
    exact Real.rpow_nonneg (hpos x (hKU j hx)).le _
  obtain ⟨_, hstep⟩ := integral_closedBall_rpow_gain_of_local_ricci g hg hn o
    (hr0 (k + 1)) hrlt ((moserUpperTimeLevel_le hab k).trans hb) (hp k) hκ hRic hf hpos hsub
  have hmid : riemannianClosedBallOf g o ((r (k + 1) + r k) / 2) ⊆
      riemannianClosedBallOf g o (r k) := by
    intro x hx
    exact hx.trans (ENNReal.ofReal_le_ofReal (by linarith))
  have hmass : (∫ x in riemannianClosedBallOf g o ((r (k + 1) + r k) / 2), f x ^ p k ∂μ) ≤
      L k := by
    apply setIntegral_mono_set (hLi k) _ (Eventually.of_forall hmid)
    filter_upwards [ae_restrict_mem (hg.closedEBall_isCompact o (r k)).measurableSet] with x hx
    exact Real.rpow_nonneg (hpos x (hKU k hx)).le _
  have hD : 0 ≤ ricciCutoffGapBound (Module.finrank ℝ E) :=
    (ricci_cutoff_gap_bound_pos (by omega)).le
  have hcoef := elliptic_moser_energy_coefficient_le (a := a) (b := b) hn hD hκ k
  have hpk0 : 0 ≤ p k := (by norm_num : (0 : ℝ) ≤ 2).trans (hp k)
  have hstep' : (L (k + 1) / V) ^ (1 / χ) ≤
      (ricciMoserStepBound (Module.finrank ℝ E) a b κ S * 16 ^ k) * (L k / V) := by
    have he : p k * χ = p (k + 1) := by
      dsimp only [p, χ]
      rw [parabolicMoserExponent_succ]
      ring
    change (∫ x in riemannianClosedBallOf g o (r (k + 1)), f x ^ (p k * χ) ∂μ) ^ (1 / χ) ≤
      (S * V ^ (1 / χ - 1)) * (ricciCutoffGapBound (Module.finrank ℝ E) / (r k - r (k + 1)) ^ 2 +
        p k * κ / 2 + 1) *
        ∫ x in riemannianClosedBallOf g o ((r (k + 1) + r k) / 2), f x ^ p k ∂μ at hstep
    rw [he] at hstep
    have hraw : L (k + 1) ^ (1 / χ) ≤
        (S * (ricciCutoffGapBound (Module.finrank ℝ E) / (r k - r (k + 1)) ^ 2 +
          p k * κ / 2 + 1)) * V ^ (1 / χ - 1) * L k := by
      have hh := hstep.trans (mul_le_mul_of_nonneg_left hmass (by positivity))
      convert hh using 1
      ring
    have hnormalized := Real.div_rpow_le_of_volume_factor (hL0 (k + 1)) hV hraw
    apply hnormalized.trans
    calc
      _ ≤ S * ((4 * ricciCutoffGapBound (Module.finrank ℝ E) / (b - a) ^ 2 + κ + 1) *
          16 ^ k) * (L k / V) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcoef hS) (div_nonneg (hL0 k) hV.le)
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_right
          (le_max_right 1 (S * (4 * ricciCutoffGapBound (Module.finrank ℝ E) /
            (b - a) ^ 2 + κ + 1)))
          (mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 16) k)
            (div_nonneg (hL0 k) hV.le))
        dsimp only [ricciMoserStepBound]
        nlinarith only [hh]
  have hh := Real.rpow_le_rpow
    (Real.rpow_nonneg (div_nonneg (hL0 (k + 1)) hV.le) _) hstep' (by linarith : 0 ≤ χ)
  rw [← Real.rpow_mul (div_nonneg (hL0 (k + 1)) hV.le), one_div_mul_cancel (by linarith : χ ≠ 0),
    Real.rpow_one] at hh
  exact hh
end DifferentialGeometry
