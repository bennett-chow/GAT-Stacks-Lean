/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalGaussianSlice
import RicciFlow.Geometry.Metric.Family.NormalChartTube
import RicciFlow.Analysis.Calculus.SupportedFiberExtension
import RicciFlow.Analysis.Heat.GaussianUniformLimit

/-! # Uniform Gaussian concentration in a retained geometric normal tube -/
set_option autoImplicit false
noncomputable section
open Set Bundle Manifold MeasureTheory Filter
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Analysis
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private def normalTubeAmplitude
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) (α : M) {P : Type*}
    (p : P → ℝ × M) {h₀ : ℝ} (R : ℝ) (a : Icc (0 : ℝ) h₀ → P → M → ℝ)
    (h : Icc (0 : ℝ) h₀) (u : P) (v : E) : ℝ :=
  (Metric.closedBall (0 : E) R).indicator (fun w =>
    normalCoordinateDensity b (coordinateMetricFrame g α) g (p u) w *
      a h u (expMap (g (p u).1) (p u).2
        (orthonormalFrameVector b (coordinateMetricFrame g α) (p u) w))) v

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem normalTube_map_continuousOn
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} {α : M}
    (T : NormalChartTube b g J α) {P : Type*} [TopologicalSpace P]
    (p : P → ℝ × M) (hp : Continuous p) (hpT : ∀ u, p u ∈ T.base) :
    ContinuousOn (fun z : P × E => expMap (g (p z.1).1) (p z.1).2
      (orthonormalFrameVector b (coordinateMetricFrame g α) (p z.1) z.2))
      (univ ×ˢ Metric.ball 0 T.radius) := by
  exact T.smooth_map.continuousOn.comp (hp.prodMap continuous_id).continuousOn
    (fun z hz => ⟨hpT z.1, hz.2⟩)

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem normalTube_density_continuousOn
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} {α : M}
    (T : NormalChartTube b g J α) {P : Type*} [TopologicalSpace P]
    (p : P → ℝ × M) (hp : Continuous p) (hpT : ∀ u, p u ∈ T.base) :
    ContinuousOn (fun z : P × E =>
      normalCoordinateDensity b (coordinateMetricFrame g α) g (p z.1) z.2)
      (univ ×ˢ Metric.ball 0 T.radius) := by
  exact T.smooth_density.continuousOn.comp (f := fun z : P × E => (p z.1, z.2))
    (hp.prodMap continuous_id).continuousOn
    (fun z hz => ⟨hpT z.1, hz.2⟩)

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem normalTubeAmplitude_continuous
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} {α : M}
    (T : NormalChartTube b g J α) {P : Type*} [TopologicalSpace P]
    (p : P → ℝ × M) (hp : Continuous p) (hpT : ∀ u, p u ∈ T.base)
    {R h₀ : ℝ} (hR : 0 < R) (hRr : R < T.radius)
    (a : Icc (0 : ℝ) h₀ → P → M → ℝ)
    (ha : Continuous (fun z : (Icc (0 : ℝ) h₀ × P) × M => a z.1.1 z.1.2 z.2))
    (hz : ∀ h u x, x ∉ riemannianClosedBallOf (g (p u).1) (p u).2 R → a h u x = 0) :
    Continuous (fun z : (Icc (0 : ℝ) h₀ × P) × E =>
      normalTubeAmplitude b g α p R a z.1.1 z.1.2 z.2) := by
  let e := coordinateMetricFrame g α
  let Y (u : P) (v : E) := expMap (g (p u).1) (p u).2
    (orthonormalFrameVector b e (p u) v)
  let F (z : (Icc (0 : ℝ) h₀ × P) × E) :=
    normalCoordinateDensity b e g (p z.1.2) z.2 * a z.1.1 z.1.2 (Y z.1.2 z.2)
  have hY := normalTube_map_continuousOn b g T p hp hpT
  have hD := normalTube_density_continuousOn b g T p hp hpT
  have hY' : ContinuousOn (fun z : (Icc (0 : ℝ) h₀ × P) × E => Y z.1.2 z.2)
      (univ ×ˢ Metric.ball 0 T.radius) :=
    hY.comp (continuous_fst.snd.prodMk continuous_snd).continuousOn
      (fun z hz => ⟨mem_univ _, hz.2⟩)
  have hD' : ContinuousOn
      (fun z : (Icc (0 : ℝ) h₀ × P) × E => normalCoordinateDensity b e g (p z.1.2) z.2)
      (univ ×ˢ Metric.ball 0 T.radius) :=
    hD.comp (f := fun z : (Icc (0 : ℝ) h₀ × P) × E => (z.1.2, z.2))
      (continuous_fst.snd.prodMk continuous_snd).continuousOn
      (fun z hz => ⟨mem_univ _, hz.2⟩)
  have hF : ContinuousOn F (univ ×ˢ Metric.ball 0 T.radius) :=
    hD'.mul (ha.comp_continuousOn (continuousOn_fst.prodMk hY'))
  have hFz : ∀ q : Icc (0 : ℝ) h₀ × P, q ∈ univ →
      ∀ v ∈ Metric.ball (0 : E) T.radius, R < ‖v‖ → F (q, v) = 0 := by
    intro q _ v hv hRv
    have hvR : Y q.2 v ∉ riemannianClosedBallOf (g (p q.2).1) (p q.2).2 R := by
      change ¬ riemannianEDistOf (g (p q.2).1) (p q.2).2 (Y q.2 v) ≤ ENNReal.ofReal R
      rw [T.radial_distance (p q.2) (hpT q.2) v hv]
      exact not_le.mpr ((ENNReal.ofReal_lt_ofReal_iff (hR.trans hRv)).mpr hRv)
    simp only [F, hz q.1 q.2 (Y q.2 v) hvR, mul_zero]
  have hc := continuousOn_closedBall_fiber_indicator isOpen_univ hRr F hF hFz
  apply continuousOn_univ.mp
  simpa only [normalTubeAmplitude, F, Y, e, univ_prod_univ] using hc

/-- The actual slice-volume Gaussian integral concentrates uniformly over
compact continuous families of times, poles and signed supported amplitudes.
The only amplitude hypothesis is joint continuity on the closed gap interval. -/
theorem normalGaussian_slice_tendstoUniformly
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} {α : M}
    (T : NormalChartTube b g J α) {P : Type*} [TopologicalSpace P] [CompactSpace P]
    (p : P → ℝ × M) (hp : Continuous p) (hpT : ∀ u, p u ∈ T.base)
    {R h₀ : ℝ} (hR : 0 < R) (hRr : R < T.radius) (hh₀ : 0 < h₀)
    (a : Icc (0 : ℝ) h₀ → P → M → ℝ)
    (ha : Continuous (fun z : (Icc (0 : ℝ) h₀ × P) × M => a z.1.1 z.1.2 z.2))
    (hz : ∀ h u x, x ∉ riemannianClosedBallOf (g (p u).1) (p u).2 R → a h u x = 0) :
    (∀ h : Icc (0 : ℝ) h₀, 0 < h.val → ∀ u,
      Integrable (fun x => gaussianPhase (Module.finrank ℝ E) h.val
        ((riemannianEDistOf (g (p u).1) x (p u).2).toReal ^ 2) * a h u x)
        (riemannianVolumeMeasure (I := I) (M := M) (g (p u).1))) ∧
    TendstoUniformly (fun h : Icc (0 : ℝ) h₀ => fun u =>
      ∫ x, gaussianPhase (Module.finrank ℝ E) h.val
        ((riemannianEDistOf (g (p u).1) x (p u).2).toReal ^ 2) * a h u x
        ∂riemannianVolumeMeasure (I := I) (M := M) (g (p u).1))
      (fun u => a ⟨0, ⟨le_rfl, hh₀.le⟩⟩ u (p u).2)
      (𝓝[{h : Icc (0 : ℝ) h₀ | 0 < h.val}] ⟨0, ⟨le_rfl, hh₀.le⟩⟩) := by
  let e := coordinateMetricFrame g α
  let Y (u : P) (v : E) := expMap (g (p u).1) (p u).2
    (orthonormalFrameVector b e (p u) v)
  let B := normalTubeAmplitude b g α p R a
  have hB := normalTubeAmplitude_continuous b g T p hp hpT hR hRr a ha hz
  have hrep (h : Icc (0 : ℝ) h₀) (hh : 0 < h.val) (u : P) :
      Integrable (fun x => gaussianPhase (Module.finrank ℝ E) h.val
        ((riemannianEDistOf (g (p u).1) x (p u).2).toReal ^ 2) * a h u x)
        (riemannianVolumeMeasure (I := I) (M := M) (g (p u).1)) ∧
      (∫ x, gaussianPhase (Module.finrank ℝ E) h.val
        ((riemannianEDistOf (g (p u).1) x (p u).2).toReal ^ 2) * a h u x
        ∂riemannianVolumeMeasure (I := I) (M := M) (g (p u).1)) =
        gaussianSpatialAverage h.val (B h u) := by
    obtain ⟨Ψ, hsrc, htgt, hΨ⟩ := T.slice (p u) (hpT u)
    exact normalGaussian_slice_integrable_and_representation b e g (p u) hh hR.le hRr
      Ψ hsrc htgt hΨ (T.radial_distance (p u) (hpT u)) (a h u)
      ((ha.comp ((continuous_const (y := (h, u))).prodMk continuous_id)).continuousOn) (hz h u)
  have hlim := gaussianSpatialAverage_tendstoUniformly hh₀ B hB
    (isCompact_closedBall (0 : E) R) (fun _ _ v hv => indicator_of_notMem hv _)
  have hzero (u : P) : B ⟨0, ⟨le_rfl, hh₀.le⟩⟩ u 0 =
      a ⟨0, ⟨le_rfl, hh₀.le⟩⟩ u (p u).2 := by
    have h0 : (0 : E) ∈ Metric.closedBall (0 : E) R := Metric.mem_closedBall_self hR.le
    simp only [B, normalTubeAmplitude, indicator_of_mem h0]
    rw [T.density_zero (p u) (hpT u), one_mul]
    have hY0 : Y u 0 = (p u).2 := by
      dsimp only [Y]
      simp only [orthonormalFrameVector, inner_zero_right, zero_smul, Finset.sum_const_zero]
      exact expMap_zero (I := I) (g (p u).1) (p u).2
    exact congrArg (a ⟨0, ⟨le_rfl, hh₀.le⟩⟩ u) hY0
  refine ⟨fun h hh u => (hrep h hh u).1, Metric.tendstoUniformly_iff.mpr ?_⟩
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp hlim ε hε, self_mem_nhdsWithin]
    with h hh hpos u
  have hu := hh u
  rw [hzero u, ← (hrep h hpos u).2] at hu
  exact hu

end HeatParametrix
