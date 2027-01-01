/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.Comparison.LocalRicciBallAverageL2
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Convex.FiniteBallAverageL2
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.LocalRicciUniformOverlap

/-! Actual finite averaging operators with local Ricci L2 and pointwise bounds. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Metric
open scoped Manifold ContDiff ENNReal ProbabilityTheory
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Integral.Measure Analysis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open Classical in
/-- Every actual covering net inherits the original L2 pointwise bound;
no overlap hypothesis or specially chosen net is needed. -/
theorem ricci_finite_average_sq_le_original_L2
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1 / 12)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 2)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    {f : M → ℝ} (hf : Continuous f) (s : Finset M)
    (hs : (s : Set M) ⊆ riemannianClosedBallOf g o (1 / 2))
    (hcover : ∀ x ∈ riemannianClosedBallOf g o (1 / 2), ∃ z ∈ s,
      riemannianEDistOf g x z ≤ ENNReal.ofReal r) :
    ∀ x ∈ riemannianClosedBallOf g o (1 / 2),
    (s.centerMass (fun z => max 0 (2 * r - (riemannianEDistOf g x z).toReal))
      (fun z => ∫ y, f y ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g z (2 * r)])) ^ 2 ≤
      (Real.exp ((Module.finrank ℝ E - 1 : ℕ) : ℝ) / (2 * r) ^ Module.finrank ℝ E) *
        (∫ y in riemannianBallOf g o 1, f y ^ 2 ∂riemannianVolumeMeasure I M g) /
          (riemannianVolumeMeasure I M g).real (riemannianBallOf g o (1 / 2)) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let μ := riemannianVolumeMeasure I M g
  let v := fun z => ∫ y, f y ∂μ[|riemannianBallOf g z (2 * r)]
  have hd (x y : M) : (riemannianEDistOf g x y).toReal = dist x y := by
    change (edist x y).toReal = _
    rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg]
  have hcov : ∀ x ∈ riemannianClosedBallOf g o (1 / 2), ∃ z ∈ s, dist x z ≤ r := by
    intro x hx
    obtain ⟨z, hz, hzx⟩ := hcover x hx
    refine ⟨z, hz, ?_⟩
    change edist x z ≤ ENNReal.ofReal r at hzx
    rwa [edist_dist, ENNReal.ofReal_le_ofReal_iff hr.le] at hzx
  intro x hx
  let w := fun z => max 0 (2 * r - dist x z)
  let W := ∑ z ∈ s, w z
  let B := (Real.exp ((Module.finrank ℝ E - 1 : ℕ) : ℝ) /
    (2 * r) ^ Module.finrank ℝ E) * (∫ y in riemannianBallOf g o 1, f y ^ 2 ∂μ) /
      μ.real (riemannianBallOf g o (1 / 2))
  have hW : 0 < W := hr.trans_le
    (le_sum_distance_tent_of_exists_dist_le s id x (hcov x hx))
  have hv (z : M) (hz : z ∈ s) : v z ^ 2 ≤ B := by
    have hh := sq_ball_average_abs_le_local_L2 g hg (by omega) o
      (by positivity : 0 < 2 * r) (by linarith) hRic (hs hz) hf.continuousOn
    have hsq := pow_le_pow_left₀ (abs_nonneg (v z))
      (abs_integral_le_integral_abs (f := f) (μ := μ[|riemannianBallOf g z (2 * r)])) 2
    rw [sq_abs] at hsq
    exact hsq.trans hh
  have hj := (even_two.convexOn_pow (𝕜 := ℝ)).map_centerMass_le
    (t := s) (w := w) (p := v) (fun _ _ => le_max_left _ _) hW (fun _ _ => mem_univ _)
  have hsum : ∑ z ∈ s, w z * v z ^ 2 ≤ W * B := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun z hz => mul_le_mul_of_nonneg_left (hv z hz) (le_max_left _ _))
  have hc : s.centerMass w (fun z => v z ^ 2) ≤ B := by
    change W⁻¹ * (∑ z ∈ s, w z * v z ^ 2) ≤ B
    apply (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hW.le)).trans_eq
    rw [← mul_assoc, inv_mul_cancel₀ hW.ne', one_mul]
  simpa only [hd] using hj.trans hc
end DifferentialGeometry
