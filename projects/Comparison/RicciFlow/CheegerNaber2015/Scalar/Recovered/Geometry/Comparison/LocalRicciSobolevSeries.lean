/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.Comparison.LocalRicciDyadicLp
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Elliptic.RicciDyadicCoefficient
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.Comparison.LocalFiniteAverageInitial
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Integration.SquareMassInterpolation
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Integration.SquareErrorDifference
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Integration.LpDyadicLimit
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.Comparison.LocalFiniteAverageRate
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.Measure.RiemannianFiniteMeanLimit
import Mathlib.Analysis.SpecificLimits.Basic
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Convex.FiniteMeanDifference
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Convex.FiniteBallAverageL2
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.LocalRicciUniformOverlap

/-! Actual finite averaging operators with local Ricci L2 and pointwise bounds. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Metric Filter
open scoped Manifold ContDiff ENNReal ProbabilityTheory Topology
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Integral.Measure Analysis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Local Ricci geometry alone gives an explicit finite-scale Sobolev estimate
on the half-ball, with the original function and gradient masses on the unit
ball. The displayed geometric-series coefficient has ratio below one. -/
theorem local_ricci_Sobolev_series_bound
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {r : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1 / 30)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 2)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    let n := Module.finrank ℝ E
    let q := 2 + 4 / (n : ℝ)
    let μ := riemannianVolumeMeasure I M g
    let K := riemannianClosedBallOf g o (1 / 2)
    let V := μ.real (riemannianBallOf g o (1 / 2))
    let F := ∫ y in riemannianBallOf g o 1, Geometry.Operator.normGradSqFun g f y ∂μ
    let C := 32 * 2 ^ (n - 1) * Real.exp ((n - 1 : ℕ) : ℝ) * localRicciEnlargedOverlap n 6
    let L := ENNReal.ofReal (C * r ^ 2) *
      ∫⁻ y in riemannianBallOf g o 1, ENNReal.ofReal (Geometry.Operator.normGradSqFun g f y) ∂μ
    let B := ENNReal.ofReal (10 * (Real.exp ((n - 1 : ℕ) : ℝ) * 8 ^ n) *
      Analysis.localRicciPoincareBound n * r *
      Real.sqrt ((Real.exp ((n - 1 : ℕ) : ℝ) / (15 * r) ^ n) * F / V))
    let J := ENNReal.ofReal (Real.sqrt ((Real.exp ((n - 1 : ℕ) : ℝ) / (2 * r) ^ n) *
      (∫ y in riemannianBallOf g o 1, f y ^ 2 ∂μ) / V))
    eLpNorm f (ENNReal.ofReal q) (μ.restrict K) ≤
      μ K ^ (1 / q) * J +
      (B ^ (q - 2) * (2 * L + 2 * L * (1 / 4))) ^ (1 / q) *
        (1 - (2 : ℝ≥0∞) ^ (-2 / ((n : ℝ) + 2)))⁻¹ := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let n := Module.finrank ℝ E
  let q : ℝ := 2 + 4 / (n : ℝ)
  let μ := riemannianVolumeMeasure I M g
  let K := riemannianClosedBallOf g o (1 / 2)
  let V := μ.real (riemannianBallOf g o (1 / 2))
  let F := ∫ y in riemannianBallOf g o 1, Geometry.Operator.normGradSqFun g f y ∂μ
  let C := 32 * 2 ^ (n - 1) * Real.exp ((n - 1 : ℕ) : ℝ) * localRicciEnlargedOverlap n 6
  let G := ∫⁻ y in riemannianBallOf g o 1,
    ENNReal.ofReal (Geometry.Operator.normGradSqFun g f y) ∂μ
  let L := ENNReal.ofReal (C * r ^ 2) * G
  let D := 10 * (Real.exp ((n - 1 : ℕ) : ℝ) * 8 ^ n) * Analysis.localRicciPoincareBound n
  let H := Real.exp ((n - 1 : ℕ) : ℝ)
  let B := ENNReal.ofReal (D * r * Real.sqrt ((H / (15 * r) ^ n) * F / V))
  let σ : ℝ≥0∞ := 2 ^ ((n : ℝ) / 2 - 1)
  let R := fun j : ℕ => r * (1 / (2 : ℝ)) ^ j
  have hq : 2 ≤ q := by
    dsimp only [q]
    exact le_add_of_nonneg_right (by positivity)
  have hq0 : 0 ≤ q := le_trans (by norm_num) hq
  obtain ⟨s, hnet, _hlim, _hinc, hseries⟩ := exists_local_ricci_dyadic_Lp_series
    g hg hn o hr hr1 hq hRic hf
  let a := fun j x => (s j).centerMass
    (fun z => max 0 (2 * R j - (riemannianEDistOf g x z).toReal))
    (fun z => ∫ y, f y ∂μ[|riemannianBallOf g z (2 * R j)])
  have hV : 0 < V := by
    have hv := riemannianBall_volume_ne_zero_ne_top g hg o (by norm_num : (0 : ℝ) < 1 / 2)
    exact ENNReal.toReal_pos hv.1 hv.2
  have hF : 0 ≤ F := integral_nonneg (Geometry.Operator.normGradSqFun_nonneg g f)
  have hB (j : ℕ) : ENNReal.ofReal (D * R j *
      Real.sqrt ((H / (15 * R j) ^ n) * F / V)) = B * σ ^ j := by
    rw [Analysis.ricci_dyadic_pointwise_factor n D H hr hF hV (Real.exp_pos _).le j,
      ENNReal.ofReal_mul' (by positivity), ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num only [ENNReal.ofReal_ofNat]
    rfl
  have hL (j : ℕ) : ENNReal.ofReal (C * R j ^ 2) * G = L * (1 / 4) ^ j :=
    Analysis.ricci_dyadic_square_factor C r G j
  change eLpNorm f (ENNReal.ofReal q) (μ.restrict K) ≤ eLpNorm (a 0) (ENNReal.ofReal q)
    (μ.restrict K) + ∑' j, (ENNReal.ofReal (D * R j *
      Real.sqrt ((H / (15 * R j) ^ n) * F / V)) ^ (q - 2) *
      (2 * (ENNReal.ofReal (C * R j ^ 2) * G) +
        2 * (ENNReal.ofReal (C * R (j + 1) ^ 2) * G))) ^ (1 / q) at hseries
  simp_rw [hB, hL] at hseries
  rw [ENNReal.tsum_dyadic_interpolation L B σ (1 / 4) hq,
    Analysis.ricci_dyadic_interpolation_ratio (by omega : 0 < n)] at hseries
  have hK : MeasurableSet K := (hg.closedEBall_isCompact o (1 / 2)).measurableSet
  have ha : AEStronglyMeasurable (a 0) (μ.restrict K) :=
    (hnet 0).2.2.aestronglyMeasurable hK
  let J := Real.sqrt ((H / (2 * r) ^ n) *
    (∫ y in riemannianBallOf g o 1, f y ^ 2 ∂μ) / V)
  have hpt : ∀ᵐ x ∂μ.restrict K, ‖a 0 x‖ ≤ J := by
    filter_upwards [ae_restrict_mem hK] with x hx
    have hh := ricci_finite_average_sq_le_original_L2 g hg hn o hr
      (hr1.trans (by norm_num)) hRic hf.continuous (s 0) (hnet 0).1
      (by simpa only [pow_zero, mul_one] using (hnet 0).2.1) x hx
    simpa only [Real.norm_eq_abs, a, R, J, H, n, V, μ, pow_zero, mul_one] using!
      Real.abs_le_sqrt hh
  have hinit := eLpNorm_le_of_ae_bound (p := ENNReal.ofReal q) ha hpt
  simp only [Measure.restrict_apply_univ, ENNReal.toReal_ofReal hq0, ← one_div] at hinit
  exact hseries.trans (add_le_add hinit le_rfl)
end DifferentialGeometry
