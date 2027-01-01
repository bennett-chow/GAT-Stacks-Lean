/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.Comparison.LocalRicciDyadicAverages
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

/-- Actual Ricci finite averages satisfy canonical Lq increment bounds and a
series bound for the Lq norm of the same original function. Every term is
expressed in the original gradient mass and explicit geometric coefficients;
no Sobolev estimate is assumed. -/
theorem exists_local_ricci_dyadic_Lp_series
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {r₀ q : ℝ}
    (hr₀ : 0 < r₀) (hr₀1 : r₀ ≤ 1 / 30) (hq : 2 ≤ q)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 2)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    let R := fun j : ℕ => r₀ * (1 / (2 : ℝ)) ^ j
    let μ := riemannianVolumeMeasure I M g
    let K := riemannianClosedBallOf g o (1 / 2)
    let C := 32 * 2 ^ (Module.finrank ℝ E - 1) * Real.exp ((Module.finrank ℝ E - 1 : ℕ) : ℝ) *
      localRicciEnlargedOverlap (Module.finrank ℝ E) 6
    let G := ∫⁻ y in riemannianBallOf g o 1,
      ENNReal.ofReal (Geometry.Operator.normGradSqFun g f y) ∂μ
    let L := fun j => ENNReal.ofReal (C * (R j) ^ 2) * G
    let B := fun j => ENNReal.ofReal
      (10 * (Real.exp ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * 8 ^ Module.finrank ℝ E) *
        Analysis.localRicciPoincareBound (Module.finrank ℝ E) * R j *
        Real.sqrt ((Real.exp ((Module.finrank ℝ E - 1 : ℕ) : ℝ) /
          (15 * R j) ^ Module.finrank ℝ E) *
          (∫ y in riemannianBallOf g o 1, Geometry.Operator.normGradSqFun g f y ∂μ) /
          μ.real (riemannianBallOf g o (1 / 2))))
    let T := fun j => (B j ^ (q - 2) * (2 * L j + 2 * L (j + 1))) ^ (1 / q)
    ∃ s : ℕ → Finset M,
    let a := fun j x => (s j).centerMass
      (fun z => max 0 (2 * R j - (riemannianEDistOf g x z).toReal))
      (fun z => ∫ y, f y ∂μ[|riemannianBallOf g z (2 * R j)])
    (∀ j, (s j : Set M) ⊆ K ∧
      (∀ x ∈ K, ∃ z ∈ s j, riemannianEDistOf g x z ≤ ENNReal.ofReal (R j)) ∧
      ContinuousOn (a j) K) ∧
    (∀ x ∈ K, Tendsto (fun j => a j x) atTop (𝓝 (f x))) ∧
    (∀ j, eLpNorm (fun x => a (j + 1) x - a j x) (ENNReal.ofReal q) (μ.restrict K) ≤ T j) ∧
    eLpNorm f (ENNReal.ofReal q) (μ.restrict K) ≤
      eLpNorm (a 0) (ENNReal.ofReal q) (μ.restrict K) + ∑' j, T j := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  dsimp only
  obtain ⟨s, hnet, herr, hlim, hinc⟩ := exists_local_ricci_dyadic_average_sequence
    g hg hn o hr₀ hr₀1 hRic hf
  refine ⟨s, hnet, hlim, ?_⟩
  let R := fun j : ℕ => r₀ * (1 / (2 : ℝ)) ^ j
  let μ := riemannianVolumeMeasure I M g
  let K := riemannianClosedBallOf g o (1 / 2)
  let a := fun j x => (s j).centerMass
    (fun z => max 0 (2 * R j - (riemannianEDistOf g x z).toReal))
    (fun z => ∫ y, f y ∂μ[|riemannianBallOf g z (2 * R j)])
  have hK : MeasurableSet K := (hg.closedEBall_isCompact o (1 / 2)).measurableSet
  have ha (j : ℕ) : AEStronglyMeasurable (a j) (μ.restrict K) :=
    (hnet j).2.2.aestronglyMeasurable hK
  have hf' : AEStronglyMeasurable f (μ.restrict K) := hf.continuous.aestronglyMeasurable
  have hb (j : ℕ) := lintegral_sq_difference_le_two_errors (μ.restrict K) f
    (a (j + 1)) (a j) (hf'.sub (ha (j + 1))) (hf'.sub (ha j)) (herr (j + 1)) (herr j)
  have hpt (j : ℕ) : ∀ᵐ x ∂μ.restrict K,
      ‖a (j + 1) x - a j x‖ₑ ≤ ENNReal.ofReal
        (10 * (Real.exp ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * 8 ^ Module.finrank ℝ E) *
          Analysis.localRicciPoincareBound (Module.finrank ℝ E) * R j *
          Real.sqrt ((Real.exp ((Module.finrank ℝ E - 1 : ℕ) : ℝ) /
            (15 * R j) ^ Module.finrank ℝ E) *
            (∫ y in riemannianBallOf g o 1, Geometry.Operator.normGradSqFun g f y ∂μ) /
            μ.real (riemannianBallOf g o (1 / 2)))) := by
    filter_upwards [ae_restrict_mem hK] with x hx
    have hh := ENNReal.ofReal_le_ofReal (hinc j x hx)
    simpa only [← ofReal_norm, Real.norm_eq_abs, abs_sub_comm] using hh
  have hlq (j : ℕ) := eLpNorm_le_of_square_mass_and_ae_bound (μ.restrict K)
    ((ha (j + 1)).sub (ha j)) hq (hpt j) (hb j)
  simp only [add_comm] at hlq
  refine ⟨hlq, ?_⟩
  have hq1 : 1 ≤ ENNReal.ofReal q := by
    exact (by norm_num : (1 : ℝ≥0∞) = ENNReal.ofReal 1).trans_le
      (ENNReal.ofReal_le_ofReal (by linarith))
  have hlim' : ∀ᵐ x ∂μ.restrict K, Tendsto (fun j => a j x) atTop (𝓝 (f x)) := by
    filter_upwards [ae_restrict_mem hK] with x hx
    exact hlim x hx
  exact (eLpNorm_limit_le_initial_add_tsum_increments (μ.restrict K)
    hq1 a ha hf' hlim').trans (add_le_add le_rfl (ENNReal.tsum_le_tsum hlq))
end DifferentialGeometry
