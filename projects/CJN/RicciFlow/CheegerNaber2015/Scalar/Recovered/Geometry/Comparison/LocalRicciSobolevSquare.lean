/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.Comparison.LocalRicciSobolev
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Elliptic.LocalRicciSobolevConstant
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

/-- The geometric half-ball Sobolev bound in squared real-norm form, with
one coefficient multiplying the original function and gradient square masses. -/
theorem local_ricci_Sobolev_square_bound
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 2)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    let n := Module.finrank ℝ E
    let q := 2 + 4 / (n : ℝ)
    let μ := riemannianVolumeMeasure I M g
    let V := μ.real (riemannianBallOf g o (1 / 2))
    (lpNorm f (ENNReal.ofReal q) (μ.restrict (riemannianClosedBallOf g o (1 / 2)))) ^ 2 ≤
      (2 * (localRicciSobolevBound n (1 / 60)) ^ 2) * V ^ (2 / q - 1) *
        ((∫ y in riemannianBallOf g o 1, Geometry.Operator.normGradSqFun g f y ∂μ) +
          ∫ y in riemannianBallOf g o 1, f y ^ 2 ∂μ) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let μ := riemannianVolumeMeasure I M g
  let n := Module.finrank ℝ E
  let q : ℝ := 2 + 4 / (n : ℝ)
  let V := μ (riemannianBallOf g o (1 / 2))
  let F := ∫ y in riemannianBallOf g o 1, Geometry.Operator.normGradSqFun g f y ∂μ
  let U := ∫ y in riemannianBallOf g o 1, f y ^ 2 ∂μ
  let S := localRicciSobolevBound n (1 / 60)
  change (lpNorm f (ENNReal.ofReal q)
    (μ.restrict (riemannianClosedBallOf g o (1 / 2)))) ^ 2 ≤
      (2 * S ^ 2) * V.toReal ^ (2 / q - 1) * (F + U)
  have hS : 0 ≤ S := (local_ricci_Sobolev_bound_pos n (1 / 60)).le
  have hF : 0 ≤ F := integral_nonneg (Geometry.Operator.normGradSqFun_nonneg g f)
  have hU : 0 ≤ U := integral_nonneg (fun y => sq_nonneg (f y))
  have hv := riemannianBall_volume_ne_zero_ne_top g hg o (by norm_num : (0 : ℝ) < 1 / 2)
  have hV0 : V ≠ 0 := hv.1
  have hVT : V ≠ ⊤ := hv.2
  have hV : 0 < V.toReal := ENNReal.toReal_pos hV0 hVT
  have hh := local_ricci_Sobolev_dimension_bound g hg hn o hRic hf
  change eLpNorm f (ENNReal.ofReal q) (μ.restrict (riemannianClosedBallOf g o (1 / 2))) ≤
    ENNReal.ofReal S * ((ENNReal.ofReal U) ^ (1 / (2 : ℝ)) +
      (ENNReal.ofReal F) ^ (1 / (2 : ℝ))) * V ^ (1 / q - 1 / 2) at hh
  have hfin : ENNReal.ofReal S * ((ENNReal.ofReal U) ^ (1 / (2 : ℝ)) +
      (ENNReal.ofReal F) ^ (1 / (2 : ℝ))) * V ^ (1 / q - 1 / 2) ≠ ⊤ := by
    apply ENNReal.mul_ne_top _ (ENNReal.rpow_ne_top_of_ne_zero hV0 hVT)
    apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    apply ENNReal.add_ne_top.mpr
    exact ⟨ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top,
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top⟩
  have hreal := ENNReal.toReal_le_toReal (ne_top_of_le_ne_top hfin hh) hfin |>.mpr hh
  have hnrm : lpNorm f (ENNReal.ofReal q)
      (μ.restrict (riemannianClosedBallOf g o (1 / 2))) ≤
      S * (Real.sqrt U + Real.sqrt F) * V.toReal ^ (1 / q - 1 / 2) := by
    have hUT : (ENNReal.ofReal U) ^ (1 / (2 : ℝ)) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
    have hFT : (ENNReal.ofReal F) ^ (1 / (2 : ℝ)) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
    simpa only [lpNorm, ENNReal.toReal_mul, ENNReal.toReal_add hUT hFT,
      ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hS, ENNReal.toReal_ofReal hU,
      ENNReal.toReal_ofReal hF, ← Real.sqrt_eq_rpow] using hreal
  have hs : (Real.sqrt U + Real.sqrt F) ^ 2 ≤ 2 * (F + U) := by
    nlinarith [sq_nonneg (Real.sqrt U - Real.sqrt F), Real.sq_sqrt hU, Real.sq_sqrt hF]
  have hpow : (V.toReal ^ (1 / q - 1 / 2)) ^ (2 : ℕ) = V.toReal ^ (2 / q - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hV.le]
    congr 1
    ring
  have hh2 := pow_le_pow_left₀ lpNorm_nonneg hnrm 2
  rw [mul_pow, mul_pow, hpow] at hh2
  apply hh2.trans
  have hbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (sq_nonneg S))
    (Real.rpow_nonneg hV.le (2 / q - 1))
  convert hbound using 1
  ring
end DifferentialGeometry
