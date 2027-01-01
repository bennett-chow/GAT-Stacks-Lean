/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Estimates.LocalL2Sup
import DifferentialGeometry.Geometry.Metric.Distance.Topology

/-! Rank-independent metric L2-to-sup control on buffered Riemannian balls.
The lower Ricci bound supplies the relative volume estimate. A local
Lipschitz bound and the actual normalized squared-distance average yield
uniform control at half the averaging radius. -/

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal ProbabilityTheory
namespace RicciFlow.Analysis.Estimates
open DifferentialGeometry Geometry.Operator Geometry.Riemannian
  Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A small normalized squared-distance average and a Lipschitz bound force
uniform smallness on the inner ball, without dependence on the target space. -/
theorem dist_le_of_average_sq_le_of_lipschitzOnWith
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o : M)
    {δ R L ε : ℝ} (hδ : 0 ≤ δ) (hR : 0 < R) (hscale : δ * R ≤ 1)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
    (hL : 0 ≤ L) (hε : 0 < ε) {Y : Type*} [PseudoMetricSpace Y] (f : M → Y) (z : Y)
    (hfi : IntegrableOn (fun x => dist (f x) z ^ 2) (riemannianBallOf g o (4 * R))
      (riemannianVolumeMeasure I M g))
    (hsmall : (∫ x, dist (f x) z ^ 2
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o (4 * R)]) ≤
        localL2SupThreshold (Module.finrank ℝ E) L ε * R ^ 2) :
    letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
    letI : PseudoMetricSpace M := g.toPseudoMetricSpace
    LipschitzOnWith (Real.toNNReal L) f (riemannianBallOf g o (3 * R)) →
    ∀ x ∈ riemannianBallOf g o (2 * R), dist (f x) z ≤ ε * R := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  intro hlip
  let w : M → ℝ := fun x => dist (f x) z
  have hwi : IntegrableOn (fun x => w x ^ 2) (riemannianBallOf g o (4 * R))
      (riemannianVolumeMeasure I M g) := hfi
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
  have hxlarge : ε * R < w x := lt_of_not_ge hlarge
  let B := riemannianBallOf g x (τ * R)
  have hbuffer : riemannianBallOf g x (τ * R) ⊆ riemannianBallOf g o (3 * R) := by
    intro y hy
    have ht := (riemannianEDistOf_triangle g o x y).trans_lt (ENNReal.add_lt_add hx hy)
    have ht' : riemannianEDistOf g o y < ENNReal.ofReal (2 * R + τ * R) := by
      simpa only [ENNReal.ofReal_add (by positivity : 0 ≤ 2 * R) (by positivity : 0 ≤ τ * R)]
        using ht
    exact ht'.trans_le (ENNReal.ofReal_le_ofReal (by nlinarith [hτ16]))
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
  have hlower : ∀ y ∈ B, ε ^ 2 * R ^ 2 / 4 ≤ w y ^ 2 := by
    intro y hy
    have hxbuffer : x ∈ riemannianBallOf g o (3 * R) :=
      riemannianBallOf_mono g o (by linarith : 2 * R ≤ 3 * R) hx
    have hdiff := hlip.dist_le_mul y (hbuffer hy) x hxbuffer
    rw [Real.coe_toNNReal _ hL] at hdiff
    have hdist : dist y x ≤ τ * R := by
      apply le_of_lt
      rw [← edist_lt_ofReal]
      change riemannianEDistOf g y x < ENNReal.ofReal (τ * R)
      rw [riemannianEDistOf_comm]
      exact hy
    have hdiffReal : dist (f y) (f x) ≤ L * (τ * R) :=
      hdiff.trans (mul_le_mul_of_nonneg_left hdist hL)
    have htriangle : w x ≤ w y + dist (f y) (f x) := by
      have ht := dist_triangle (f x) (f y) z
      dsimp [w]
      simpa only [dist_comm, add_comm] using ht
    have hwy : ε * R / 2 < w y := by
      have hb := mul_le_mul_of_nonneg_right hLτ hR.le
      nlinarith only [hxlarge, hdiffReal, htriangle, hb, mul_pos hε hR]
    have hp := mul_nonneg (show 0 ≤ w y + ε * R / 2 by dsimp [w]; positivity)
      (sub_nonneg.mpr hwy.le)
    nlinarith only [hp]
  have havgLower : ε ^ 2 * R ^ 2 / 4 ≤ ∫ y, w y ^ 2 ∂μ[|B] := by
    have hb := integral_mono_ae (integrable_const (ε ^ 2 * R ^ 2 / 4)) hBi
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
  have hthreshold : D * (localL2SupThreshold n L ε * R ^ 2) = ε ^ 2 * R ^ 2 / 8 := by
    change D * (ε ^ 2 / (8 * D) * R ^ 2) = _
    field_simp
  rw [hthreshold] at havgUpper
  have hpositive : 0 < ε ^ 2 * R ^ 2 := mul_pos (sq_pos_of_pos hε) (pow_pos hR 2)
  linarith only [havgLower, havgUpper, hpositive]

end RicciFlow.Analysis.Estimates
