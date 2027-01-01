/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Convex.FiniteMeanDifference
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Convex.FiniteApproximation
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Measure.BallProbability
import DifferentialGeometry.Geometry.Metric.Distance.Topology
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Actual shrinking-ball means converge to the value of a locally continuous scalar. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff ENNReal ProbabilityTheory Topology
namespace DifferentialGeometry
open Geometry.Riemannian Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual tent averages over arbitrary finite nets converge pointwise to the
original continuous function as their radii shrink. The nets need not be nested;
only their coverage and actual locations in the fixed compact half-ball matter. -/
theorem tendsto_riemannian_finite_ball_averages
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o : M)
    {f : M → ℝ} (hf : ContinuousOn f (riemannianBallOf g o 2))
    {r : ℕ → ℝ} (hr : ∀ j, 0 < r j) (hr1 : ∀ j, r j ≤ 1 / 12)
    (hrt : Tendsto r atTop (𝓝 0)) (s : ℕ → Finset M)
    (hs : ∀ j, (s j : Set M) ⊆ riemannianClosedBallOf g o (1 / 2))
    (hcover : ∀ j, ∀ x ∈ riemannianClosedBallOf g o (1 / 2), ∃ z ∈ s j,
      riemannianEDistOf g x z ≤ ENNReal.ofReal (r j)) :
    ∀ x ∈ riemannianClosedBallOf g o (1 / 2),
    Tendsto (fun j => (s j).centerMass
      (fun z => max 0 (2 * r j - (riemannianEDistOf g x z).toReal))
      (fun z => ∫ y, f y ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g z (2 * r j)]))
      atTop (𝓝 (f x)) := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  have hd (x z : M) : (riemannianEDistOf g x z).toReal = dist x z := by
    change (edist x z).toReal = _
    rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg]
  have hKU : riemannianClosedBallOf g o 1 ⊆ riemannianBallOf g o 2 := by
    intro x hx
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff
      (by norm_num : (0 : ℝ) < 2)).mpr (by norm_num))
  have hfi : IntegrableOn f (riemannianClosedBallOf g o 1) μ :=
    (hf.mono hKU).integrableOn_compact (hg.closedEBall_isCompact o 1)
  intro x hx
  have hxU : x ∈ riemannianBallOf g o 2 := by
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff
      (by norm_num : (0 : ℝ) < 2)).mpr (by norm_num))
  have hfc := (hf x hxU).continuousAt
    ((isOpen_lt (continuous_riemannianEDist g o) continuous_const).mem_nhds hxU)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨d, hd0, hfd⟩ := Metric.continuousAt_iff.mp hfc (ε / 2) (half_pos hε)
  filter_upwards [hrt.eventually (gt_mem_nhds (by positivity : 0 < d / 4))] with j hj
  have hcov : ∃ z ∈ s j, dist x z ≤ r j := by
    obtain ⟨z, hz, hxz⟩ := hcover j x hx
    refine ⟨z, hz, ?_⟩
    change edist x z ≤ ENNReal.ofReal (r j) at hxz
    rwa [edist_dist, ENNReal.ofReal_le_ofReal_iff (hr j).le] at hxz
  have hW : 0 < ∑ z ∈ s j, max 0 (2 * r j - dist x z) :=
    (hr j).trans_le (Metric.le_sum_distance_tent_of_exists_dist_le (s j) id x hcov)
  have hb : |f x - (s j).centerMass (fun z => max 0 (2 * r j - dist x z))
      (fun z => ∫ y, f y ∂μ[|riemannianBallOf g z (2 * r j)])| ≤ ε / 2 := by
    apply Finset.abs_sub_centerMass_le_of_pos_weights (s j)
      (fun _ _ => le_max_left _ _) hW
    intro z hz hwz
    have hzx : dist x z < 2 * r j := by
      have hh := (lt_max_iff.mp hwz).resolve_left (lt_irrefl 0)
      linarith
    let B := riemannianBallOf g z (2 * r j)
    let ν := μ[|B]
    have hm := riemannianBall_volume_ne_zero_ne_top g hg z
      (mul_pos (by norm_num : (0 : ℝ) < 2) (hr j))
    let : IsProbabilityMeasure ν := ProbabilityTheory.cond_isProbabilityMeasure_of_finite hm.1 hm.2
    have hBK : B ⊆ riemannianClosedBallOf g o 1 := by
      intro y hy
      have hz' : dist o z ≤ 1 / 2 := by
        have hh := hs j hz
        change edist o z ≤ ENNReal.ofReal (1 / (2 : ℝ)) at hh
        rwa [edist_dist, ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hh
      have hy' : dist z y < 2 * r j := by
        change edist z y < ENNReal.ofReal (2 * r j) at hy
        rwa [edist_lt_ofReal] at hy
      change edist o y ≤ ENNReal.ofReal 1
      rw [edist_dist]
      apply ENNReal.ofReal_le_ofReal
      have ht := dist_triangle o z y
      linarith [hr1 j]
    have hi : Integrable f ν := (hfi.mono_set hBK).smul_measure (ENNReal.inv_ne_top.mpr hm.1)
    have he : (∫ y, f x - f y ∂ν) = f x - ∫ y, f y ∂ν := by
      rw [integral_sub (integrable_const (f x)) hi]
      simp
    rw [← he]
    have hh := norm_integral_le_of_norm_le_const (μ := ν) (C := ε / 2)
      (f := fun y => f x - f y)
      (ProbabilityTheory.ae_cond_of_forall_mem
        (isOpen_lt (continuous_riemannianEDist g z) continuous_const).measurableSet (by
          intro y hy
          have hy' : dist z y < 2 * r j := by
            change edist z y < ENNReal.ofReal (2 * r j) at hy
            rwa [edist_lt_ofReal] at hy
          have hdxy : dist y x < d := by
            rw [dist_comm]
            have ht := dist_triangle x z y
            linarith
          simpa only [Real.norm_eq_abs, Real.dist_eq, abs_sub_comm] using (hfd hdxy).le))
    simpa [Measure.real, Real.norm_eq_abs] using hh
  simp only [hd, Real.dist_eq, abs_sub_comm]
  exact hb.trans_lt (half_lt_self hε)
end DifferentialGeometry
