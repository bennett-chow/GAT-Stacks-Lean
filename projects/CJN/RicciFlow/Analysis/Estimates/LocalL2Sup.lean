/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Comparison.MovingBallAverages
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Metric.BallGradientLipschitz

/-! Local L2-to-sup control from buffered actual gradients and lower Ricci curvature. -/

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal ProbabilityTheory
namespace RicciFlow.Analysis.Estimates
open DifferentialGeometry Geometry.Operator Geometry.Riemannian
  Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison Integral.Measure

/-- The dimensionless radius used to detect a large value by a local L2 average. -/
def localL2SupRadiusRatio (L ε : ℝ) : ℝ := min (1 / 16) (ε / (4 * (L + 1)))

/-- A dimensionless L2 threshold for an `ε R²` bound under gradient control `L R`. -/
def localL2SupThreshold (n : ℕ) (L ε : ℝ) : ℝ :=
  ε ^ 2 / (8 * (Real.exp (6 * ((n - 1 : ℕ) : ℝ)) * (6 / localL2SupRadiusRatio L ε) ^ n))

/-- Positivity of the interpolation radius for nonnegative gradient and
positive error coefficients. -/
theorem localL2SupRadiusRatio_pos {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 < ε) :
    0 < localL2SupRadiusRatio L ε := by
  unfold localL2SupRadiusRatio
  positivity

/-- The interpolation threshold is positive and depends only on the printed numerical inputs. -/
theorem localL2SupThreshold_pos (n : ℕ) {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 < ε) :
    0 < localL2SupThreshold n L ε := by
  have hτ := localL2SupRadiusRatio_pos hL hε
  unfold localL2SupThreshold
  positivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A small normalized L2 average on `B_(4R)` and an actual gradient bound on
`B_(3R)` force uniform smallness on `B_(2R)`. The lower-Ricci volume comparison
is derived, so no noncollapse or supplied doubling hypothesis is needed. -/
theorem abs_le_of_average_sq_le_of_gradient_bound
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o : M)
    {δ R L ε : ℝ} (hδ : 0 ≤ δ) (hR : 0 < R) (hscale : δ * R ≤ 1)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
    (hL : 0 ≤ L) (hε : 0 < ε) {w : M → ℝ}
    (hw : ContMDiffOn I 𝓘(ℝ, ℝ) 1 w (riemannianBallOf g o (3 * R)))
    (hgrad : ∀ x ∈ riemannianBallOf g o (3 * R), Real.sqrt (normGradSqFun g w x) ≤ L * R)
    (hwi : IntegrableOn (fun x => w x ^ 2) (riemannianBallOf g o (4 * R))
      (riemannianVolumeMeasure I M g))
    (hsmall : (∫ x, w x ^ 2
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o (4 * R)]) ≤
        localL2SupThreshold (Module.finrank ℝ E) L ε * R ^ 4) :
    ∀ x ∈ riemannianBallOf g o (2 * R), |w x| ≤ ε * R ^ 2 := by
  let μ := riemannianVolumeMeasure I M g
  let Ω := riemannianBallOf g o (4 * R)
  let n := Module.finrank ℝ E
  let τ := localL2SupRadiusRatio L ε
  let D := Real.exp (6 * ((n - 1 : ℕ) : ℝ)) * (6 / τ) ^ n
  have hτ : 0 < τ := localL2SupRadiusRatio_pos hL hε
  have hτ16 : τ ≤ 1 / 16 := min_le_left _ _
  have hτeps : τ ≤ ε / (4 * (L + 1)) := min_le_right _ _
  have hLτ : L * τ ≤ ε / 4 := by
    have hb := (le_div_iff₀ (by positivity : 0 < 4 * (L + 1))).mp hτeps
    nlinarith only [hb, hτ.le]
  have hD : 0 < D := by dsimp only [D]; positivity
  have hΩmass := riemannianBall_volume_ne_zero_ne_top g hg o (by positivity : 0 < 4 * R)
  have hWi : Integrable (fun x => w x ^ 2) μ[|Ω] := by
    unfold ProbabilityTheory.cond
    exact hwi.smul_measure (by simpa using hΩmass.1)
  intro x hx
  by_contra hlarge
  have hxlarge : ε * R ^ 2 < |w x| := lt_of_not_ge hlarge
  let B := riemannianBallOf g x (τ * R)
  have hbuffer : riemannianBallOf g x (R / 2) ⊆ riemannianBallOf g o (3 * R) := by
    intro y hy
    have ht := (riemannianEDistOf_triangle g o x y).trans_lt (ENNReal.add_lt_add hx hy)
    have ht' : riemannianEDistOf g o y < ENNReal.ofReal (2 * R + R / 2) := by
      simpa only [ENNReal.ofReal_add (by positivity : 0 ≤ 2 * R) (by positivity : 0 ≤ R / 2)]
        using ht
    exact ht'.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
  have hsub : B ⊆ Ω := by
    intro y hy
    have ht := (riemannianEDistOf_triangle g o x y).trans_lt (ENNReal.add_lt_add hx hy)
    have ht' : riemannianEDistOf g o y < ENNReal.ofReal (2 * R + τ * R) := by
      simpa only [ENNReal.ofReal_add (by positivity : 0 ≤ 2 * R) (by positivity : 0 ≤ τ * R)]
        using ht
    exact ht'.trans_le (ENNReal.ofReal_le_ofReal (by nlinarith only [hτ16, hR]))
  have hBmass := riemannianBall_volume_ne_zero_ne_top g hg x (mul_pos hτ hR)
  let : IsProbabilityMeasure μ[|B] :=
    isProbabilityMeasure_cond_riemannianBall g hg x (mul_pos hτ hR)
  have hBi : Integrable (fun y => w y ^ 2) μ[|B] := by
    unfold ProbabilityTheory.cond
    exact (hwi.mono_set hsub).smul_measure (by simpa using hBmass.1)
  have hBopen : IsOpen B := isOpen_lt (continuous_riemannianEDist g x) continuous_const
  have hlower : ∀ y ∈ B, ε ^ 2 * R ^ 4 / 4 ≤ w y ^ 2 := by
    intro y hy
    let K : ℝ≥0 := ⟨L * R, mul_nonneg hL hR.le⟩
    have hdiff := enorm_sub_le_edist_mul_of_ball_gradient_bound g hg x
      (r := τ * R) (ρ := R / 2) (mul_nonneg hτ.le hR.le)
      (by nlinarith only [hτ16, hR]) (hw.mono hbuffer)
      (K := K) (fun z hz => hgrad z (hbuffer hz))
      (x := x) (y := y) (by
        change riemannianEDistOf g x x ≤ ENNReal.ofReal (τ * R)
        rw [riemannianEDistOf_self]
        exact bot_le) (show riemannianEDistOf g x y ≤ ENNReal.ofReal (τ * R) from
          (show riemannianEDistOf g x y < ENNReal.ofReal (τ * R) from hy).le)
    have hdist : riemannianEDistOf g x y ≤ ENNReal.ofReal (τ * R) := hy.le
    have hdiff' : ENNReal.ofReal |w y - w x| ≤ ENNReal.ofReal ((τ * R) * (L * R)) := by
      rw [Real.enorm_eq_ofReal_abs] at hdiff
      calc
        _ ≤ riemannianEDistOf g x y * (K : ℝ≥0∞) := hdiff
        _ ≤ ENNReal.ofReal (τ * R) * (K : ℝ≥0∞) := mul_le_mul' hdist le_rfl
        _ = _ := by
          rw [ENNReal.ofReal_mul (mul_nonneg hτ.le hR.le),
            show ENNReal.ofReal (L * R) = (K : ℝ≥0∞) from @ENNReal.ofReal_coe_nnreal K]
    have hdiffReal : |w y - w x| ≤ (τ * R) * (L * R) :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hdiff'
    have htriangle : |w x| ≤ |w y| + |w y - w x| := by
      have hb := abs_add_le (w y) (w x - w y)
      simpa only [add_sub_cancel, abs_sub_comm] using hb
    have hwy : ε * R ^ 2 / 2 < |w y| := by
      have hb := mul_le_mul_of_nonneg_right hLτ (sq_nonneg R)
      nlinarith only [hxlarge, hdiffReal, htriangle, hb, mul_pos hε (sq_pos_of_pos hR)]
    have habs : |w y| ^ 2 = w y ^ 2 := sq_abs _
    have hp := mul_nonneg (by positivity : 0 ≤ |w y| + ε * R ^ 2 / 2)
      (sub_nonneg.mpr hwy.le)
    nlinarith only [habs, hp]
  have havgLower : ε ^ 2 * R ^ 4 / 4 ≤ ∫ y, w y ^ 2 ∂μ[|B] := by
    have hb := integral_mono_ae (integrable_const (ε ^ 2 * R ^ 4 / 4)) hBi
      (ProbabilityTheory.ae_cond_of_forall_mem hBopen.measurableSet hlower)
    simpa using hb
  have hdist : riemannianEDistOf g x o ≤ ENNReal.ofReal (2 * R) := by
    rw [riemannianEDistOf_comm]
    exact hx.le
  have hmass := moving_ball_volume_le_scaledRicci_power g hg hδ hRic x o
    (d := 2 * R) (r := τ * R) (R := 4 * R) (by positivity) (mul_pos hτ hR)
    (by positivity) hdist (by nlinarith only [hτ16, hR])
  have hratio : (2 * R + 4 * R) / (τ * R) = 6 / τ := by
    field_simp
    ring
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hN : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn1, Nat.cast_one]
  have hN0 : 0 ≤ (n : ℝ) - 1 := by rw [← hN]; positivity
  have hexp : δ * ((n : ℝ) - 1) * (2 * R + 4 * R) ≤ 6 * ((n - 1 : ℕ) : ℝ) := by
    rw [hN]
    nlinarith only [mul_le_mul_of_nonneg_right hscale hN0]
  have hcoef : Real.exp (δ * ((n : ℝ) - 1) * (2 * R + 4 * R)) *
      ((2 * R + 4 * R) / (τ * R)) ^ n ≤ D := by
    rw [hratio]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp) (by positivity)
  have hmassD : μ Ω ≤ ENNReal.ofReal D * μ B :=
    hmass.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hcoef) le_rfl)
  have havgUpper := ProbabilityTheory.integral_cond_le_of_mass_le hsub
    hBmass.1 hBmass.2 hΩmass.2 hD.le hmassD (fun y => w y ^ 2) (fun y => sq_nonneg _)
    hWi hsmall
  have hthreshold : D * (localL2SupThreshold n L ε * R ^ 4) = ε ^ 2 * R ^ 4 / 8 := by
    change D * (ε ^ 2 / (8 * D) * R ^ 4) = _
    field_simp
  rw [hthreshold] at havgUpper
  have hpositive : 0 < ε ^ 2 * R ^ 4 := mul_pos (sq_pos_of_pos hε) (pow_pos hR 4)
  linarith only [havgLower, havgUpper, hpositive]

end RicciFlow.Analysis.Estimates
