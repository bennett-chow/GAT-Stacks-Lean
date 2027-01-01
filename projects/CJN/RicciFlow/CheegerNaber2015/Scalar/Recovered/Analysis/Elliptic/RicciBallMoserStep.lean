/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Elliptic.RicciBallSobolevGain
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Elliptic.EllipticMoserCoefficient

/-! The actual elliptic Moser recurrence for power masses on decreasing balls. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Analysis
/-- The geometric cutoff coefficient together with an explicitly supplied
Sobolev constant; the maximum ensures a valid logarithmic iteration cost. -/
def ricciMoserStepBound (n : ℕ) (a b κ S : ℝ) : ℝ :=
  max 1 (S * (4 * ricciCutoffGapBound n / (b - a) ^ 2 + κ + 1))
end DifferentialGeometry.Analysis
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

omit [ConnectedSpace M] in
/-- Smooth positive local functions have integrable powers on every compact
closed ball strictly inside their domain. -/
theorem integrableOn_closedBall_rpow_of_local_positive
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 0 < Module.finrank ℝ E) (o : M) {r : ℝ} (hr : r < 2)
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f (riemannianBallOf g o 2))
    (hpos : ∀ x ∈ riemannianBallOf g o 2, 0 < f x) (p : ℝ) :
    IntegrableOn (fun x => f x ^ p) (riemannianClosedBallOf g o r)
      (riemannianVolumeMeasure I M g) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hKU : riemannianClosedBallOf g o r ⊆ riemannianBallOf g o 2 := by
    intro x hx
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff
      (by norm_num : (0 : ℝ) < 2)).mpr hr)
  exact ((hf.continuousOn.mono hKU).rpow_const
    (fun x hx => Or.inl (hpos x (hKU hx)).ne')).integrableOn_compact (hg.closedEBall_isCompact o r)

/-- The geometric cutoff, local subsolution equation and separately supplied
Sobolev inequality imply the actual nested-ball mass recurrence. -/
theorem closedBall_moser_power_step
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {a b κ S : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b < 2) (hκ : 0 ≤ κ) (hS : 0 ≤ S)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 2)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    (hSob : ∀ ψ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ riemannianBallOf g o 2 →
      (∫ x, |ψ x| ^ (2 * parabolicMoserGain (Module.finrank ℝ E))
        ∂riemannianVolumeMeasure I M g) ^ (1 / parabolicMoserGain (Module.finrank ℝ E)) ≤
        S * ((∫ x, normGradSqFun g ψ x ∂riemannianVolumeMeasure I M g) +
          ∫ x, ψ x ^ 2 ∂riemannianVolumeMeasure I M g))
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f (riemannianBallOf g o 2))
    (hpos : ∀ x ∈ riemannianBallOf g o 2, 0 < f x)
    (hsub : ∀ x ∈ riemannianBallOf g o 2, -κ * f x ≤ laplacian (LeviCivita g) g f x)
    (k : ℕ) :
    let r := moserUpperTimeLevel a b
    let p := parabolicMoserExponent (Module.finrank ℝ E) 2
    let L := fun j => ∫ x in riemannianClosedBallOf g o (r j), f x ^ p j
      ∂riemannianVolumeMeasure I M g
    L (k + 1) ≤ ((ricciMoserStepBound (Module.finrank ℝ E) a b κ S * 16 ^ k) * L k) ^
      parabolicMoserGain (Module.finrank ℝ E) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let μ := riemannianVolumeMeasure I M g
  let r := moserUpperTimeLevel a b
  let p := parabolicMoserExponent (Module.finrank ℝ E) 2
  let χ := parabolicMoserGain (Module.finrank ℝ E)
  let L := fun j => ∫ x in riemannianClosedBallOf g o (r j), f x ^ p j ∂μ
  have hr0 (j : ℕ) : 0 ≤ r j := ha.trans (moserUpperTimeLevel_lt hab j).le
  have hr2 (j : ℕ) : r j < 2 := (moserUpperTimeLevel_le hab j).trans_lt hb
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
  obtain ⟨_, hstep⟩ := integral_closedBall_rpow_gain_of_sobolev g hg hn o
    (hr0 (k + 1)) hrlt (hr2 k).le (hp k) hκ hχ hS hRic hSob hf hpos hsub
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
  have hstep' : L (k + 1) ^ (1 / χ) ≤
      (ricciMoserStepBound (Module.finrank ℝ E) a b κ S * 16 ^ k) * L k := by
    have he : p k * χ = p (k + 1) := by
      dsimp only [p, χ]
      rw [parabolicMoserExponent_succ]
      ring
    change (∫ x in riemannianClosedBallOf g o (r (k + 1)), f x ^ (p k * χ) ∂μ) ^ (1 / χ) ≤
      S * (ricciCutoffGapBound (Module.finrank ℝ E) / (r k - r (k + 1)) ^ 2 +
        p k * κ / 2 + 1) *
        ∫ x in riemannianClosedBallOf g o ((r (k + 1) + r k) / 2), f x ^ p k ∂μ at hstep
    rw [he] at hstep
    apply hstep.trans
    calc
      _ ≤ S * (ricciCutoffGapBound (Module.finrank ℝ E) / (r k - r (k + 1)) ^ 2 +
          p k * κ / 2 + 1) * L k :=
        mul_le_mul_of_nonneg_left hmass (by positivity)
      _ ≤ S * ((4 * ricciCutoffGapBound (Module.finrank ℝ E) / (b - a) ^ 2 + κ + 1) *
          16 ^ k) * L k := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcoef hS) (hL0 k)
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_right
          (le_max_right 1 (S * (4 * ricciCutoffGapBound (Module.finrank ℝ E) /
            (b - a) ^ 2 + κ + 1))) (mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 16) k) (hL0 k))
        dsimp only [ricciMoserStepBound]
        nlinarith only [hh]
  have hh := Real.rpow_le_rpow (Real.rpow_nonneg (hL0 (k + 1)) _) hstep' (by linarith : 0 ≤ χ)
  rw [← Real.rpow_mul (hL0 (k + 1)), one_div_mul_cancel (by linarith : χ ≠ 0),
    Real.rpow_one] at hh
  exact hh
end DifferentialGeometry
