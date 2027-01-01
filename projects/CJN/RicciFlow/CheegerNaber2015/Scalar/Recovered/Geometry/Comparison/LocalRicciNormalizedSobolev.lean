/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.Comparison.LocalRicciSobolevSeries
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Integration.SobolevInterpolationHomogeneity
import RicciFlow.Geometry.Comparison.RiemannianBallVolume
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

/-- A local Ricci lower bound gives the normalized half-ball Sobolev estimate
with explicit dimension-and-radius coefficients. No Sobolev hypothesis, volume
lower bound or gradient bound is supplied. -/
theorem local_ricci_normalized_Sobolev_bound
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
    let V := μ (riemannianBallOf g o (1 / 2))
    let F := ENNReal.ofReal (∫ y in riemannianBallOf g o 1,
      Geometry.Operator.normGradSqFun g f y ∂μ)
    let U := ENNReal.ofReal (∫ y in riemannianBallOf g o 1, f y ^ 2 ∂μ)
    let C := 32 * 2 ^ (n - 1) * Real.exp ((n - 1 : ℕ) : ℝ) * localRicciEnlargedOverlap n 6
    let b := ENNReal.ofReal (10 * (Real.exp ((n - 1 : ℕ) : ℝ) * 8 ^ n) *
      Analysis.localRicciPoincareBound n * r * Real.sqrt (Real.exp ((n - 1 : ℕ) : ℝ) /
        (15 * r) ^ n))
    let c₀ := ENNReal.ofReal (Real.sqrt (Real.exp ((n - 1 : ℕ) : ℝ) / (2 * r) ^ n))
    let c₁ := (b ^ (q - 2) * ((2 + 2 * (1 / 4)) * ENNReal.ofReal (C * r ^ 2))) ^ (1 / q) *
      (1 - (2 : ℝ≥0∞) ^ (-2 / ((n : ℝ) + 2)))⁻¹
    eLpNorm f (ENNReal.ofReal q) (μ.restrict K) ≤
      (c₀ * U ^ (1 / (2 : ℝ)) + c₁ * F ^ (1 / (2 : ℝ))) * V ^ (1 / q - 1 / 2) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let n := Module.finrank ℝ E
  let q : ℝ := 2 + 4 / (n : ℝ)
  let K := riemannianClosedBallOf g o (1 / 2)
  let V := μ (riemannianBallOf g o (1 / 2))
  let F := ∫ y in riemannianBallOf g o 1, Geometry.Operator.normGradSqFun g f y ∂μ
  let U := ∫ y in riemannianBallOf g o 1, f y ^ 2 ∂μ
  let C := 32 * 2 ^ (n - 1) * Real.exp ((n - 1 : ℕ) : ℝ) * localRicciEnlargedOverlap n 6
  let D := 10 * (Real.exp ((n - 1 : ℕ) : ℝ) * 8 ^ n) * Analysis.localRicciPoincareBound n
  let H := Real.exp ((n - 1 : ℕ) : ℝ)
  let b := ENNReal.ofReal (D * r * Real.sqrt (H / (15 * r) ^ n))
  let c₀ := ENNReal.ofReal (Real.sqrt (H / (2 * r) ^ n))
  have hv := riemannianBall_volume_ne_zero_ne_top g hg o (by norm_num : (0 : ℝ) < 1 / 2)
  have hV : 0 < V.toReal := ENNReal.toReal_pos hv.1 hv.2
  have hF : 0 ≤ F := integral_nonneg (Geometry.Operator.normGradSqFun_nonneg g f)
  have hU : 0 ≤ U := integral_nonneg (fun y => sq_nonneg (f y))
  have hD : 0 ≤ D := by
    dsimp only [D]
    exact mul_nonneg (by positivity) (Analysis.local_ricci_poincare_bound_pos n).le
  have hq : 2 ≤ q := le_add_of_nonneg_right (by positivity)
  have hgi : IntegrableOn (Geometry.Operator.normGradSqFun g f) (riemannianBallOf g o 1) μ :=
    ((Geometry.Operator.normGradSqFun_contMDiff g hf).continuous.continuousOn.integrableOn_compact
      (hg.closedEBall_isCompact o 1)).mono_set
      (fun y hy => (show riemannianEDistOf g o y < ENNReal.ofReal 1 from hy).le)
  have hG : (∫⁻ y in riemannianBallOf g o 1,
      ENNReal.ofReal (Geometry.Operator.normGradSqFun g f y) ∂μ) = ENNReal.ofReal F :=
    (ofReal_integral_eq_lintegral_ofReal hgi
      (Eventually.of_forall (Geometry.Operator.normGradSqFun_nonneg g f))).symm
  have hmass : μ K = V := riemannianClosedBallOf_volume_eq_ball g hg o (by norm_num)
  have hB : ENNReal.ofReal (D * r * Real.sqrt ((H / (15 * r) ^ n) * F / V.toReal)) =
      b * (ENNReal.ofReal F / V) ^ (1 / (2 : ℝ)) := by
    rw [ENNReal.ofReal_sqrt_mass_factor (mul_nonneg hD hr.le) (by positivity) hF hV,
      ENNReal.ofReal_toReal hv.2]
  have hJ : ENNReal.ofReal (Real.sqrt ((H / (2 * r) ^ n) * U / V.toReal)) =
      c₀ * (ENNReal.ofReal U / V) ^ (1 / (2 : ℝ)) := by
    have hh := ENNReal.ofReal_sqrt_mass_factor (b := 1) (by norm_num)
      (a := H / (2 * r) ^ n) (by positivity) hU hV
    simpa only [one_mul, ENNReal.ofReal_toReal (show V ≠ ⊤ from hv.2)] using hh
  have hh := local_ricci_Sobolev_series_bound g hg hn o hr hr1 hRic hf
  change eLpNorm f (ENNReal.ofReal q) (μ.restrict K) ≤
    μ K ^ (1 / q) * ENNReal.ofReal (Real.sqrt ((H / (2 * r) ^ n) * U / V.toReal)) +
    (ENNReal.ofReal (D * r * Real.sqrt ((H / (15 * r) ^ n) * F / V.toReal)) ^ (q - 2) *
      (2 * (ENNReal.ofReal (C * r ^ 2) * _) + 2 * (ENNReal.ofReal (C * r ^ 2) * _) *
        (1 / 4))) ^ (1 / q) * (1 - (2 : ℝ≥0∞) ^ (-2 / ((n : ℝ) + 2)))⁻¹ at hh
  rw [hG, hmass, hB, hJ, ENNReal.initial_mass_volume_homogeneity c₀ _ _ hv.1 hv.2 q] at hh
  have he : 2 * (ENNReal.ofReal (C * r ^ 2) * ENNReal.ofReal F) +
      2 * (ENNReal.ofReal (C * r ^ 2) * ENNReal.ofReal F) * (1 / 4) =
      ((2 + 2 * (1 / 4)) * ENNReal.ofReal (C * r ^ 2)) * ENNReal.ofReal F := by ring
  rw [he, ENNReal.square_mass_interpolation_homogeneity _ _ _ _ hq] at hh
  apply hh.trans_eq
  change c₀ * ENNReal.ofReal U ^ (1 / (2 : ℝ)) * V ^ (1 / q - 1 / 2) +
    ((b ^ (q - 2) * ((2 + 2 * (1 / 4)) * ENNReal.ofReal (C * r ^ 2))) ^ (1 / q) *
      ENNReal.ofReal F ^ (1 / (2 : ℝ)) * V ^ (1 / q - 1 / 2)) *
        (1 - (2 : ℝ≥0∞) ^ (-2 / ((n : ℝ) + 2)))⁻¹ = _
  ring
end DifferentialGeometry
