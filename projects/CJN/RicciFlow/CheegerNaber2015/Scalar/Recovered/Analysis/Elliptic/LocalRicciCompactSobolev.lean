/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.Comparison.LocalRicciSobolevSquare
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Operator.GradientEnergySupport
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

/-- The geometric Sobolev inequality for every smooth test supported in the
open half-ball. All three integrals are over the whole manifold, matching the
compact power-test API without extra extension or integrability assumptions. -/
theorem local_ricci_compact_Sobolev
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 2)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hsupp : tsupport f ⊆ riemannianBallOf g o (1 / 2)) :
    let n := Module.finrank ℝ E
    let q := 2 + 4 / (n : ℝ)
    let μ := riemannianVolumeMeasure I M g
    let V := μ.real (riemannianBallOf g o (1 / 2))
    (∫ y, |f y| ^ q ∂μ) ^ (2 / q) ≤
      (2 * (localRicciSobolevBound n (1 / 60)) ^ 2) * V ^ (2 / q - 1) *
        ((∫ y, Geometry.Operator.normGradSqFun g f y ∂μ) + ∫ y, f y ^ 2 ∂μ) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let μ := riemannianVolumeMeasure I M g
  let n := Module.finrank ℝ E
  let q : ℝ := 2 + 4 / (n : ℝ)
  let K := riemannianClosedBallOf g o (1 / 2)
  have hq : 0 < q := by dsimp only [q]; positivity
  have hsK : tsupport f ⊆ K := fun x hx =>
    (show riemannianEDistOf g o x < ENNReal.ofReal (1 / (2 : ℝ)) from hsupp hx).le
  have hs1 : tsupport f ⊆ riemannianBallOf g o 1 :=
    hsupp.trans (riemannianBallOf_mono g o (by norm_num))
  have hmass : (∫ y in riemannianBallOf g o 1, f y ^ 2 ∂μ) = ∫ y, f y ^ 2 ∂μ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs1 h)), zero_pow (by decide)]
  have hgrad : (∫ y in riemannianBallOf g o 1, Geometry.Operator.normGradSqFun g f y ∂μ) =
      ∫ y, Geometry.Operator.normGradSqFun g f y ∂μ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    exact image_eq_zero_of_notMem_tsupport
      (fun h => hx (hs1 (tsupport_normGradSqFun_subset g f h)))
  have hpower : (∫ y in K, |f y| ^ q ∂μ) = ∫ y, |f y| ^ q ∂μ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hsK h)), abs_zero,
      Real.zero_rpow hq.ne']
  have hh := local_ricci_Sobolev_square_bound g hg hn o hRic hf
  dsimp only at hh
  rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hq).ne'
    ENNReal.ofReal_ne_top hf.continuous.aestronglyMeasurable,
    ENNReal.toReal_ofReal hq.le] at hh
  simp only [Real.norm_eq_abs] at hh
  rw [hpower, hmass, hgrad, ← Real.rpow_natCast, ← Real.rpow_mul
    (integral_nonneg (fun y => Real.rpow_nonneg (abs_nonneg (f y)) q))] at hh
  have he : q⁻¹ * (2 : ℝ) = 2 / q := by ring
  simpa only [Nat.cast_ofNat, he] using! hh
end DifferentialGeometry
