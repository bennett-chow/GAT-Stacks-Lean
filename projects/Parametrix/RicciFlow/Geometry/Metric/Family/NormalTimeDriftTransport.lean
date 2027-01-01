/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.NormalTimeDriftChart
import RicciFlow.Analysis.Heat.Evolving.ParametrixCoefficients

/-! # The actual leading amplitude solves the existing geometric transport equation -/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped Topology ContDiff Manifold InnerProductSpace
open DifferentialGeometry
open RicciFlow.Geometry.Exponential RicciFlow.Geometry.Manifold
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

/-- The original geometric coefficient B is the actual log-Jacobian Euler
term plus the actual inverse-defined time drift. -/
theorem NormalTimeDriftChart.geometric_coefficient (e : E ≃L[ℝ] F)
    (d : NormalTimeDriftChart b g f A r) {p : ℝ × M} (hp : p ∈ A)
    {v : F} (hv : v ∈ Metric.ball 0 r) :
    HeatParametrix.geometricTransportCoefficient g (p.1, p.2, originalNormalMap b f g p v) =
      (1 / 2 : ℝ) * fderiv ℝ (fun w => Real.log (originalNormalDensity b f g p w)) v v +
        (1 / 2 : ℝ) * ⟪v, d.normal.moving.drift (p, v)⟫_ℝ := by
  have hs : (p, v) ∈ d.normal.moving.graph.source := by
    rw [d.normal.source_eq]
    exact ⟨hp, hv⟩
  have h := d.normal.transport_coefficient p ⟨v, hs⟩
  simpa only [HeatParametrix.geometricTransportCoefficient, normalDistanceSq,
    e.toLinearEquiv.finrank_eq] using h

/-- The explicit amplitude satisfies the genuine Euler transport equation at
all normal vectors, including zero. No transport equation is an input. -/
theorem NormalTimeDriftChart.amplitude_transport (e : E ≃L[ℝ] F)
    (d : NormalTimeDriftChart b g f A r) {p : ℝ × M} (hp : p ∈ A)
    {v : F} (hv : v ∈ Metric.ball 0 r) :
    fderiv ℝ (d.amplitude p) v v +
      HeatParametrix.geometricTransportCoefficient g (p.1, p.2, originalNormalMap b f g p v) *
        d.amplitude p v = 0 := by
  let : CompleteSpace F := FiniteDimensional.complete ℝ F
  have hs : (p, v) ∈ d.normal.moving.graph.source := by
    rw [d.normal.source_eq]
    exact ⟨hp, hv⟩
  have hstar : StarConvex ℝ (0 : F) (Metric.ball 0 r) :=
    (convex_ball (0 : F) r).starConvex (Metric.mem_ball_self d.radius_pos)
  have hw : ContinuousOn (fun w => d.normal.moving.drift (p, w)) (Metric.ball 0 r) :=
    d.normal.drift_smooth.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hw => ⟨hp, hw⟩)
  have hj := ((d.normal.density_contDiffAt p ⟨v, hs⟩).log
    (d.jacobian_pos hp hv).ne').differentiableAt (by simp)
  have hd := RadialTransport.hasDerivAt_movingAmplitude_smul Metric.isOpen_ball hstar hw hv hj
  have ha : ContDiffAt ℝ ∞ (d.amplitude p) v := by
    have h := d.amplitude_smooth.contMDiffAt (x := (p, v))
      ((d.base_open.prod Metric.isOpen_ball).mem_nhds ⟨hp, hv⟩)
    exact (h.comp v (contMDiffAt_const.prodMk contMDiffAt_id)).contDiffAt
  have he : HasFDerivAt (d.amplitude p) (fderiv ℝ (d.amplitude p) v) ((1 : ℝ) • v) := by
    simpa only [one_smul] using (ha.differentiableAt (by simp)).hasFDerivAt
  have hd' := he.comp_hasDerivAt 1 ((hasDerivAt_id (1 : ℝ)).smul_const v)
  have hsame := hd'.unique hd
  simp only [one_smul] at hsame
  rw [d.geometric_coefficient e hp hv, hsame]
  change -(_ : ℝ) * d.amplitude p v + _ = 0
  ring

end RicciFlow.Geometry.Metric.Family
