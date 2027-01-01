/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.NormalTimeDriftTransport
import RicciFlow.Analysis.ODE.NormalizedRadialUniqueness

/-! # The explicit drift amplitude is the existing actual radial integrating factor -/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped Topology ContDiff Manifold InnerProductSpace
open DifferentialGeometry
open RicciFlow.Geometry.Exponential
namespace RicciFlow.Geometry.Metric.Family
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F}
  {g : ℝ → SmoothRiemannianMetric I M}
  {f : Fin (Module.finrank ℝ F) → ∀ p : ℝ × M, TangentSpace I p.2}
  {A : Set (ℝ × M)} {r : ℝ}

/-- The actual geometric coefficient in the retained normal chart is smooth
through the radial origin. -/
theorem NormalTimeDriftChart.coefficient_contDiffOn (e : E ≃L[ℝ] F)
    (d : NormalTimeDriftChart b g f A r) {p : ℝ × M} (hp : p ∈ A) :
    ContDiffOn ℝ ∞ (fun v => HeatParametrix.geometricTransportCoefficient g
      (p.1, p.2, originalNormalMap b f g p v)) (Metric.ball 0 r) := by
  have hj : ContDiffOn ℝ ∞ (fun w => Real.log (originalNormalDensity b f g p w))
      (Metric.ball 0 r) := by
    intro w hw
    have hs : (p, w) ∈ d.normal.moving.graph.source := by
      rw [d.normal.source_eq]
      exact ⟨hp, hw⟩
    exact ((d.normal.density_contDiffAt p ⟨w, hs⟩).log
      (d.jacobian_pos hp hw).ne').contDiffWithinAt
  have hw : ContDiffOn ℝ ∞ (fun w => d.normal.moving.drift (p, w)) (Metric.ball 0 r) := by
    intro w hw
    have hh := d.normal.drift_smooth.contMDiffAt (x := (p, w))
      ((d.base_open.prod Metric.isOpen_ball).mem_nhds ⟨hp, hw⟩)
    exact ((hh.comp w (contMDiffAt_const.prodMk contMDiffAt_id)).contDiffAt).contDiffWithinAt
  have hh : ContDiffOn ℝ ∞ (fun w =>
      (1 / 2 : ℝ) * fderiv ℝ (fun z => Real.log (originalNormalDensity b f g p z)) w w +
        (1 / 2 : ℝ) * ⟪w, d.normal.moving.drift (p, w)⟫_ℝ) (Metric.ball 0 r) := by
    intro w hw'
    have hj' := (hj.contDiffAt (Metric.isOpen_ball.mem_nhds hw')).fderiv_right
      (m := ∞) (by simp)
    exact ((contDiffAt_const.mul (hj'.clm_apply contDiffAt_id)).add
      (contDiffAt_const.mul (contDiffAt_id.inner ℝ
        (hw.contDiffAt (Metric.isOpen_ball.mem_nhds hw'))))).contDiffWithinAt
  exact hh.congr (fun w hw => d.geometric_coefficient e hp hw)

/-- The actual geometric transport coefficient vanishes on the normal center. -/
theorem NormalTimeDriftChart.coefficient_zero (e : E ≃L[ℝ] F)
    (d : NormalTimeDriftChart b g f A r) {p : ℝ × M} (hp : p ∈ A) :
    HeatParametrix.geometricTransportCoefficient g
      (p.1, p.2, originalNormalMap b f g p 0) = 0 := by
  have hb := d.geometric_coefficient e hp (Metric.mem_ball_self d.radius_pos)
  simpa only [map_zero, inner_zero_left, mul_zero, add_zero] using hb

/-- The actual amplitude has its radial derivative with the same geometric B. -/
theorem NormalTimeDriftChart.hasDerivAt_amplitude_smul (e : E ≃L[ℝ] F)
    (d : NormalTimeDriftChart b g f A r) {p : ℝ × M} (hp : p ∈ A)
    {w : F} (hw : w ∈ Metric.ball 0 r) :
    HasDerivAt (fun t : ℝ => d.amplitude p (t • w))
      (-HeatParametrix.geometricTransportCoefficient g
        (p.1, p.2, originalNormalMap b f g p w) * d.amplitude p w) 1 := by
  have ha : ContDiffAt ℝ ∞ (d.amplitude p) w := by
    have hh := d.amplitude_smooth.contMDiffAt (x := (p, w))
      ((d.base_open.prod Metric.isOpen_ball).mem_nhds ⟨hp, hw⟩)
    exact (hh.comp w (contMDiffAt_const.prodMk contMDiffAt_id)).contDiffAt
  have he : HasFDerivAt (d.amplitude p) (fderiv ℝ (d.amplitude p) w) ((1 : ℝ) • w) := by
    simpa only [one_smul] using (ha.differentiableAt (by simp)).hasFDerivAt
  have hd := he.comp_hasDerivAt 1 ((hasDerivAt_id (1 : ℝ)).smul_const w)
  apply hd.congr_deriv
  have ht := d.amplitude_transport e hp hw
  simp only [one_smul]
  linarith

/-- The exact formula computes the same literal integrating factor already
used in the recursive parametrix construction. -/
theorem NormalTimeDriftChart.amplitude_eq_integratingFactor (e : E ≃L[ℝ] F)
    (d : NormalTimeDriftChart b g f A r) {p : ℝ × M} (hp : p ∈ A)
    {v : F} (hv : v ∈ Metric.ball 0 r) :
    d.amplitude p v = RadialTransport.integratingFactor
      (fun w => HeatParametrix.geometricTransportCoefficient g
        (p.1, p.2, originalNormalMap b f g p w)) v := by
  have hstar : StarConvex ℝ (0 : F) (Metric.ball 0 r) :=
    (convex_ball (0 : F) r).starConvex (Metric.mem_ball_self d.radius_pos)
  have hc : ContinuousOn (d.amplitude p) (Metric.ball 0 r) :=
    d.amplitude_smooth.continuousOn.comp (f := fun w : F => (p, w))
      (continuous_const.prodMk continuous_id).continuousOn (fun _ hw => ⟨hp, hw⟩)
  have hB : ContDiffOn ℝ 1 (fun w => HeatParametrix.geometricTransportCoefficient g
      (p.1, p.2, originalNormalMap b f g p w)) (Metric.ball 0 r) :=
    (d.coefficient_contDiffOn e hp).of_le (by simp)
  exact RadialTransport.eq_integratingFactor_of_radial_equation
    (U := Metric.ball 0 r) (f := d.amplitude p)
    (B := fun w => HeatParametrix.geometricTransportCoefficient g
      (p.1, p.2, originalNormalMap b f g p w)) (v := v)
    Metric.isOpen_ball hstar hB (d.coefficient_zero e hp)
    hc (d.amplitude_zero hp) (fun w hw => d.hasDerivAt_amplitude_smul e hp hw) hv

end RicciFlow.Geometry.Metric.Family
