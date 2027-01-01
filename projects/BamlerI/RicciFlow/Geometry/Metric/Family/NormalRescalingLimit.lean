/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.NormalChartTube
import RicciFlow.Geometry.Metric.Family.CompactVolumeDomination
import RicciFlow.Topology.RescaledUniformLimit

/-!
# Actual normal-map and volume-density limits under parabolic rescaling

The retained normal map tends to its pole and its actual Gram density times the
evolving-volume ratio tends uniformly to one on bounded Euclidean balls. All
objects are those of the actual supplied metric family and retained frame.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open scoped ContDiff Topology Manifold ENNReal InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
namespace DifferentialGeometry.Geometry.Riemannian.Exponential
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
/-- The actual exponential/frame map takes the zero vector to the pole. -/
theorem orthonormalFrame_exp_zero
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (e : Fin (Module.finrank ℝ E) → ∀ p : ℝ × M, TangentSpace I p.2)
    (g : ℝ → SmoothRiemannianMetric I M) (p : ℝ × M) :
    expMap (g p.1) p.2 (orthonormalFrameVector b e p 0) = p.2 := by
  simp only [orthonormalFrameVector, inner_zero_right, zero_smul, Finset.sum_const_zero]
  exact expMap_zero (I := I) (g p.1) p.2

omit [SigmaCompactSpace M] in
/-- Each fixed rescaled frame vector converges through the actual normal map
to the retained pole. -/
theorem NormalChartTube.rescaled_map_tendsto
    {b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E}
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {α : M}
    (T : NormalChartTube b g J α) {p : ℝ × M} (hp : p ∈ T.base) (v : E) :
    Tendsto (fun τ : ℝ => expMap (g p.1) p.2
      (orthonormalFrameVector b (coordinateMetricFrame g α) p (Real.sqrt τ • v)))
      (𝓝 0) (𝓝 p.2) := by
  have hY : ContinuousAt (fun z : E => expMap (g p.1) p.2
      (orthonormalFrameVector b (coordinateMetricFrame g α) p z)) 0 :=
    (T.smooth_map.continuousOn.comp (f := fun z : E => (p, z))
      (continuous_const.prodMk continuous_id).continuousOn (fun _ hz => ⟨hp, hz⟩)).continuousAt
        (Metric.ball_mem_nhds _ T.radius_pos)
  have hr : Tendsto (fun τ : ℝ => Real.sqrt τ • v) (𝓝 0) (𝓝 (0 : E)) := by
    simpa only [Real.sqrt_zero, zero_smul] using
      (Real.continuous_sqrt.continuousAt.tendsto.smul_const v :
        Tendsto (fun τ : ℝ => Real.sqrt τ • v) (𝓝 0) (𝓝 (Real.sqrt 0 • v)))
  simpa only [orthonormalFrame_exp_zero, Function.comp_def] using hY.tendsto.comp hr

omit [SigmaCompactSpace M] in
/-- The retained coordinate frame is an isometry for the actual pole metric,
using the supplied metric regularity and the actual chart containing the pole. -/
theorem NormalChartTube.frame_inner
    {b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E}
    {g : ℝ → SmoothRiemannianMetric I M} {J J₀ : Set ℝ} {α : M}
    (T : NormalChartTube b g J α) {p : ℝ × M} (hp : p ∈ T.base)
    (hJ₀ : IsOpen J₀) (hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g J₀)
    (ht : p.1 ∈ J₀) (v w : E) :
    (g p.1).inner p.2 (orthonormalFrameVector b (coordinateMetricFrame g α) p v)
      (orthonormalFrameVector b (coordinateMetricFrame g α) p w) = inner ℝ v w := by
  have hc : p.2 ∈ (chartAt H α).source := by
    have h := T.image_chart p hp 0 (Metric.mem_ball_self T.radius_pos)
    rw [orthonormalFrame_exp_zero, extChartAt_source] at h
    exact h
  exact orthonormalFrameVector_inner b (coordinateMetricFrame g α) g p
    ((contMDiffOn_coordinateMetricFrame g α hJ₀ hg.contMDiffOn).2 p ⟨ht, hc⟩) v w

/-- The actual terminal Gram Jacobian times the actual earlier-volume ratio
converges uniformly to one on every bounded Euclidean ball. -/
theorem NormalChartTube.rescaled_volume_density_tendsto_uniformly
    {b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E}
    {g : ℝ → SmoothRiemannianMetric I M} {J J₀ : Set ℝ} {α : M}
    (T : NormalChartTube b g J α) {p : ℝ × M} (hp : p ∈ T.base)
    (hJ₀ : IsOpen J₀) (hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g J₀)
    (ht : p.1 ∈ J₀) (R : ℝ) :
    TendstoUniformlyOn
      (fun τ (v : E) => normalCoordinateDensity b (coordinateMetricFrame g α) g p
        (Real.sqrt τ • v) * riemannianVolumeDensity (g p.1) (g (p.1 - τ))
          (expMap (g p.1) p.2
            (orthonormalFrameVector b (coordinateMetricFrame g α) p (Real.sqrt τ • v))))
      (fun _ => (1 : ℝ)) (𝓝 (0 : ℝ)) (Metric.closedBall 0 R) := by
  let Y (v : E) := expMap (g p.1) p.2
    (orthonormalFrameVector b (coordinateMetricFrame g α) p v)
  let D := normalCoordinateDensity b (coordinateMetricFrame g α) g p
  let F (q : ℝ × E) := D q.2 *
    riemannianVolumeDensity (g p.1) (g (p.1 - q.1)) (Y q.2)
  have hY : ContinuousAt Y 0 :=
    (T.smooth_map.continuousOn.comp (f := fun z : E => (p, z))
      (continuous_const.prodMk continuous_id).continuousOn (fun _ hz => ⟨hp, hz⟩)).continuousAt
        (Metric.ball_mem_nhds _ T.radius_pos)
  have hD : ContinuousAt D 0 :=
    (T.smooth_density.continuousOn.comp (f := fun z : E => (p, z))
      (continuous_const.prodMk continuous_id).continuousOn (fun _ hz => ⟨hp, hz⟩)).continuousAt
        (Metric.ball_mem_nhds _ T.radius_pos)
  have hρ := riemannianVolumeDensity_family_continuousOn (g p.1) g
    (fun α i j => (chartGramMatrix_joint_contMDiffOn g J₀ hg.contMDiffOn α i j).continuousOn)
  have hρa := hρ.continuousAt (x := p) (prod_mem_nhds (hJ₀.mem_nhds ht) univ_mem)
  have hρat : ContinuousAt (fun q : ℝ × M => riemannianVolumeDensity (g p.1) (g q.1) q.2)
      (p.1 - (0 : ℝ), Y 0) := by
    simpa only [sub_zero, Y, orthonormalFrame_exp_zero] using hρa
  have harg : ContinuousAt (fun q : ℝ × E => (p.1 - q.1, Y q.2)) (0, 0) :=
    (continuousAt_const.sub continuousAt_fst).prodMk
      (hY.comp (x := ((0, 0) : ℝ × E)) (g := Y) (f := fun q : ℝ × E => q.2) continuousAt_snd)
  have hcomp : ContinuousAt (fun q : ℝ × E =>
      riemannianVolumeDensity (g p.1) (g (p.1 - q.1)) (Y q.2)) (0, 0) :=
    hρat.comp (x := ((0, 0) : ℝ × E))
      (g := fun q : ℝ × M => riemannianVolumeDensity (g p.1) (g q.1) q.2)
      (f := fun q : ℝ × E => (p.1 - q.1, Y q.2)) harg
  have hFc : ContinuousAt F (0, 0) :=
    (hD.comp (x := ((0, 0) : ℝ × E)) (g := D)
      (f := fun q : ℝ × E => q.2) continuousAt_snd).mul hcomp
  have hF0 : F (0, 0) = 1 := by
    dsimp only [F, D, Y]
    rw [sub_zero, T.density_zero p hp, riemannianVolumeDensity_self, mul_one]
  have hr : Tendsto Real.sqrt (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa only [Real.sqrt_zero] using Real.continuous_sqrt.tendsto 0
  have h := RicciFlow.Topology.tendstoUniformlyOn_rescaled_of_continuousAt hFc
    (tendsto_id : Tendsto (fun τ : ℝ => τ) (𝓝 0) (𝓝 0)) hr
    (S := Metric.closedBall (0 : E) R) (C := R) (fun v hv => by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hv)
  simpa only [id_eq, hF0] using h

end DifferentialGeometry.Geometry.Riemannian.Exponential
