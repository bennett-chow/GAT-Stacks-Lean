/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.Comparison.LocalFiniteAverageApproximation
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Convex.FiniteApproximation
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Manifold.SmoothLocalExtension
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.LocalPoincareL2
import RicciFlow.CheegerNaber2015.Scalar.Recovered.MeasureTheory.FiniteOverlap

/-! Actual finite averaging approximation from Ricci comparison and local L2 Poincare.
Source: Cheeger--Colding 1996, Remark 2.82, and relative Bishop--Gromov comparison. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Metric
open scoped Manifold ContDiff ENNReal NNReal ProbabilityTheory
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry Integral.Measure BonnetMyers
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


/-- A local Ricci bound produces actual finite averages with a quadratic
approximation rate. The coefficient is dimension-only, independent of the net
scale, total volume and function. -/
theorem exists_local_ricci_finite_average_quadratic_rate
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1 / 12)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 2)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f) :
    ∃ s : Finset M, (s : Set M) ⊆ riemannianClosedBallOf g o (1 / 2) ∧
      (∀ y ∈ riemannianClosedBallOf g o (1 / 2), ∃ x ∈ s,
        riemannianEDistOf g y x ≤ ENNReal.ofReal r) ∧
    let a := fun x => s.centerMass
      (fun z => max 0 (2 * r - (riemannianEDistOf g x z).toReal))
      (fun z => ∫ y, f y ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g z (2 * r)])
    ContinuousOn a (riemannianClosedBallOf g o (1 / 2)) ∧
    (∫⁻ x in riemannianClosedBallOf g o (1 / 2), ‖f x - a x‖ₑ ^ 2
      ∂riemannianVolumeMeasure I M g) ≤
      ENNReal.ofReal (32 * 2 ^ (Module.finrank ℝ E - 1) *
        Real.exp ((Module.finrank ℝ E - 1 : ℕ) : ℝ) *
        localRicciEnlargedOverlap (Module.finrank ℝ E) 6 * r ^ 2) *
        ∫⁻ y in riemannianBallOf g o 1,
          ENNReal.ofReal (g.inner y (Geometry.Operator.gradFun g f y)
            (Geometry.Operator.gradFun g f y)) ∂riemannianVolumeMeasure I M g := by
  classical
  obtain ⟨s, hs, hcover, hover⟩ := exists_buffered_ricci_cover_enlarged_uniform
    g hg (R := 1 / 2) (by norm_num) hr (A := 6) (by norm_num)
      (by linarith) (by linarith) o hRic
  have hover' (x : M) :
      ((s.filter (fun z => riemannianEDistOf g z x ≤ ENNReal.ofReal (6 * r))).card : ℝ≥0∞) ≤
        ENNReal.ofReal (localRicciEnlargedOverlap (Module.finrank ℝ E) 6) := by
    have hh := ENNReal.ofReal_le_ofReal (hover x)
    simpa only [ENNReal.ofReal_natCast, riemannianEDistOf_comm] using hh
  obtain ⟨hc, hb⟩ := local_riemannianBall_finite_average_L2_of_cover
    g hg hn (by norm_num : (0 : ℝ) ≤ 1 / 2) hr (by linarith) o hRic hf s hs hcover hover'
  refine ⟨s, hs, hcover, hc, ?_⟩
  apply hb.trans
  let n := Module.finrank ℝ E
  let m : ℝ := ((n - 1 : ℕ) : ℝ)
  let N := localRicciEnlargedOverlap n 6
  have hN : 0 ≤ N := (local_ricci_enlarged_overlap_pos n (by norm_num : (0 : ℝ) ≤ 6)).le
  have he : Real.exp (m * (4 * r)) ≤ Real.exp m := by
    apply Real.exp_le_exp.mpr
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith)
  have hcoeff : (8 * (2 * r) ^ 2 * ((2 : ℝ) ^ (n - 1) * Real.exp (m * (4 * r)))) * N ≤
      32 * 2 ^ (n - 1) * Real.exp m * N * r ^ 2 := by
    have hh := mul_le_mul_of_nonneg_left he
      (show 0 ≤ 32 * 2 ^ (n - 1) * N * r ^ 2 by positivity)
    nlinarith only [hh]
  have hsub : riemannianBallOf g o (1 / 2 + 6 * r) ⊆ riemannianBallOf g o 1 :=
    riemannianBallOf_mono g o (by linarith)
  have hcost : ENNReal.ofReal (8 * (2 * r) ^ 2 *
        ((2 : ℝ) ^ (n - 1) * Real.exp (m * (4 * r)))) * ENNReal.ofReal N ≤
      ENNReal.ofReal (32 * 2 ^ (n - 1) * Real.exp m * N * r ^ 2) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hcoeff
  exact mul_le_mul' hcost (lintegral_mono_set hsub)
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
