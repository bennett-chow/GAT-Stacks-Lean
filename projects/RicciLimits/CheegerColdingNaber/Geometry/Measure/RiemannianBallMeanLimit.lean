/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Measure.BallProbability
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

/-- Actual normalized Riemannian ball means converge pointwise along arbitrary
positive radii tending to zero. Only continuity on one fixed ball is required. -/
theorem tendsto_riemannian_ball_average
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o : M) {R : ℝ} (hR : 0 < R) {f : M → ℝ}
    (hf : ContinuousOn f (riemannianBallOf g o R))
    {r : ℕ → ℝ} (hr : ∀ j, 0 < r j) (hrR : ∀ j, r j < R)
    (hrt : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x, f x ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o (r j)])
      atTop (𝓝 (f o)) := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  have hU := isOpen_lt (continuous_riemannianEDist g o) (continuous_const (y := ENNReal.ofReal R))
  have ho : o ∈ riemannianBallOf g o R := by
    change riemannianEDistOf g o o < ENNReal.ofReal R
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hR
  have hfc : ContinuousAt f o := (hf o ho).continuousAt (hU.mem_nhds ho)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨d, hd, hfd⟩ := Metric.continuousAt_iff.mp hfc (ε / 2) (half_pos hε)
  filter_upwards [hrt.eventually (gt_mem_nhds hd)] with j hj
  let B := riemannianBallOf g o (r j)
  let ν := μ[|B]
  have hmass := riemannianBall_volume_ne_zero_ne_top g hg o (hr j)
  let : IsProbabilityMeasure ν :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite hmass.1 hmass.2
  have hKU : riemannianClosedBallOf g o (r j) ⊆ riemannianBallOf g o R := by
    intro x hx
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hR).mpr (hrR j))
  have hi : Integrable f ν :=
    (((hf.mono hKU).integrableOn_compact (hg.closedEBall_isCompact o (r j))).mono_set
      (fun x hx => (show riemannianEDistOf g o x < ENNReal.ofReal (r j) from hx).le)).smul_measure
        (ENNReal.inv_ne_top.mpr hmass.1)
  have he : (∫ x, f x - f o ∂ν) = (∫ x, f x ∂ν) - f o := by
    rw [integral_sub hi (integrable_const (f o))]
    simp
  have hbound : ‖∫ x, f x - f o ∂ν‖ ≤ ε / 2 := by
    have hh := norm_integral_le_of_norm_le_const (μ := ν) (C := ε / 2) (f := fun x => f x - f o)
      (ProbabilityTheory.ae_cond_of_forall_mem
        (isOpen_lt (continuous_riemannianEDist g o) continuous_const).measurableSet (by
          intro x hx
          have hx' : edist o x < ENNReal.ofReal (r j) := hx
          rw [edist_dist] at hx'
          have hdist : dist x o < d := by
            rw [dist_comm]
            exact ((ENNReal.ofReal_lt_ofReal_iff (hr j)).mp hx').trans hj
          simpa only [Real.dist_eq, Real.norm_eq_abs] using (hfd hdist).le))
    simpa [Measure.real] using hh
  rw [he] at hbound
  exact (show dist (∫ x, f x ∂ν) (f o) ≤ ε / 2 by
    simpa only [dist_eq_norm] using hbound).trans_lt (half_lt_self hε)
end DifferentialGeometry
