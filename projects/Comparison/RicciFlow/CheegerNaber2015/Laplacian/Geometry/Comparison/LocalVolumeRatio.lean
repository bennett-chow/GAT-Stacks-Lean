/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.LocalDoubling

/-! Local relative volume comparison with the exact hyperbolic radial ratio. -/
noncomputable section
open Bundle Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- The exact hyperbolic radial-volume ratio controls actual concentric balls
under a Ricci lower bound only on the larger ball. -/
theorem riemannianBallOf_volume_le_hyperbolic_ratio
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o : M) {q r R : ℝ} (hq : 0 ≤ q) (hr : 0 < r) (hrR : r ≤ R)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o R)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2)))) :
    riemannianVolumeMeasure I M g (riemannianBallOf g o R) ≤
      ENNReal.ofReal (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) R /
        hyperbolicRadialVolume q (Module.finrank ℝ E - 1) r) *
      riemannianVolumeMeasure I M g (riemannianBallOf g o r) := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : IsRiemannianManifold I M := ⟨fun _ _ => rfl⟩
  let : CompleteSpace M := hg.complete
  have hEnorm : IsMetricNorm (I := I) g :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x v
  have hc := segmentBall_vol_rel_endpoint_of_ricciBoundedBelowOn g hEnorm o hq hr hrR
    (by simpa only [mul_neg] using! hRic)
  have hp := hyperbolicRadialVolume_pos (d := Module.finrank ℝ E - 1) hq hr
  have hd := (ENNReal.le_div_iff_mul_le
    (Or.inl (ENNReal.ofReal_pos.mpr hp).ne') (Or.inl ENNReal.ofReal_ne_top)).mpr hc
  rw [ENNReal.mul_div_right_comm, ← ENNReal.ofReal_div_of_pos hp] at hd
  exact hd
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
