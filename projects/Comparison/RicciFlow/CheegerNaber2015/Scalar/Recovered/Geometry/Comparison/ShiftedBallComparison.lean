/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.LocalVolumeRatio
import DifferentialGeometry.Geometry.Metric.Distance.Topology

/-! Relative volume comparison between balls with nearby centers. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Two local Bishop--Gromov comparisons control a large reference ball by a
small ball with nearby center. Only the displayed containing ball needs Ricci
control, and the estimate imposes no absolute lower volume. -/
theorem riemannianBall_volume_le_shifted_hyperbolic_ratio
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o : M) {q r R ρ : ℝ} (hq : 0 ≤ q) (hr : 0 < r) (hrR : r ≤ R)
    (hρ : 0 < ρ) (hρr : ρ ≤ 2 * r)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (max R (3 * r)))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {x : M} (hx : x ∈ riemannianClosedBallOf g o r) :
    riemannianVolumeMeasure I M g (riemannianBallOf g o R) ≤
      ENNReal.ofReal
        ((hyperbolicRadialVolume q (Module.finrank ℝ E - 1) R /
          hyperbolicRadialVolume q (Module.finrank ℝ E - 1) r) *
         (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) (2 * r) /
          hyperbolicRadialVolume q (Module.finrank ℝ E - 1) ρ)) *
        riemannianVolumeMeasure I M g (riemannianBallOf g x ρ) := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let μ := riemannianVolumeMeasure I M g
  let V := hyperbolicRadialVolume q (Module.finrank ℝ E - 1)
  have hball (a b : M) (s : ℝ) : b ∈ riemannianBallOf g a s ↔ dist a b < s := by
    change edist a b < ENNReal.ofReal s ↔ _
    rw [edist_lt_ofReal]
  have hx' : dist o x ≤ r := by
    change edist o x ≤ ENNReal.ofReal r at hx
    rwa [edist_dist, ENNReal.ofReal_le_ofReal_iff hr.le] at hx
  have hsub : riemannianBallOf g o r ⊆ riemannianBallOf g x (2 * r) := by
    intro y hy
    apply (hball x y (2 * r)).mpr
    have hy' := (hball o y r).mp hy
    have ht := dist_triangle x o y
    rw [dist_comm x o] at ht
    linarith
  have houter : riemannianBallOf g x (2 * r) ⊆
      riemannianBallOf g o (max R (3 * r)) := by
    intro y hy
    apply (hball o y _).mpr
    have hy' := (hball x y (2 * r)).mp hy
    have ht := dist_triangle o x y
    have hm := le_max_right R (3 * r)
    linarith
  have hRsub : riemannianBallOf g o R ⊆ riemannianBallOf g o (max R (3 * r)) := by
    intro y hy
    exact (show riemannianEDistOf g o y < ENNReal.ofReal R from hy).trans_le
      (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hfirst := riemannianBallOf_volume_le_hyperbolic_ratio g hg o hq hr hrR
    (ricciBoundedBelowOn_mono hRsub hRic)
  have hsecond := riemannianBallOf_volume_le_hyperbolic_ratio g hg x hq hρ hρr
    (ricciBoundedBelowOn_mono houter hRic)
  have hVnonneg : 0 ≤ V R / V r :=
    (div_pos (hyperbolicRadialVolume_pos hq (hr.trans_le hrR))
      (hyperbolicRadialVolume_pos hq hr)).le
  calc
    _ ≤ ENNReal.ofReal (V R / V r) * μ (riemannianBallOf g o r) := hfirst
    _ ≤ ENNReal.ofReal (V R / V r) * μ (riemannianBallOf g x (2 * r)) :=
      mul_le_mul' le_rfl (measure_mono hsub)
    _ ≤ ENNReal.ofReal (V R / V r) *
        (ENNReal.ofReal (V (2 * r) / V ρ) * μ (riemannianBallOf g x ρ)) :=
      mul_le_mul' le_rfl hsecond
    _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul hVnonneg]
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
