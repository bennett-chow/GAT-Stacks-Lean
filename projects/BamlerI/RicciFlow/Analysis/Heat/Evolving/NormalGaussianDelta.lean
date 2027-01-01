/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalGaussianSlice
import RicciFlow.Geometry.Metric.Family.NormalChartTube
import RicciFlow.Analysis.Calculus.SupportedFiberExtension

/-!
# Signed Gaussian delta limits in a retained normal tube

The actual evolving metric volume and its actual normal Gram density are kept
through the limit. Jointly continuous signed amplitudes with a strict common
normal support suffice; no positivity of the amplitude is used.
-/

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

/-- The actual geometric Gaussian with a continuous signed supported amplitude
is integrable and converges to its amplitude at the initial pole. -/
theorem normalGaussian_slice_tendsto
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} {α : M}
    (T : NormalChartTube b g J α) {s : ℝ} {y : M} (hsy : (s, y) ∈ T.base)
    {R : ℝ} (hR : 0 < R) (hRr : R < T.radius) (a : ℝ → M → ℝ)
    (ha : ContinuousOn (Function.uncurry a) ({t | (t, y) ∈ T.base} ×ˢ univ))
    (hz : ∀ t, (t, y) ∈ T.base → ∀ x,
      x ∉ riemannianClosedBallOf (g t) y R → a t x = 0) :
    (∀ t, (t, y) ∈ T.base → s < t →
      Integrable (fun x => gaussianPhase (Module.finrank ℝ E) (t - s)
        ((riemannianEDistOf (g t) x y).toReal ^ 2) * a t x)
        (riemannianVolumeMeasure (I := I) (M := M) (g t))) ∧
    Tendsto (fun t => ∫ x, gaussianPhase (Module.finrank ℝ E) (t - s)
      ((riemannianEDistOf (g t) x y).toReal ^ 2) * a t x
      ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) (𝓝[>] s) (𝓝 (a s y)) := by
  let A := {t : ℝ | (t, y) ∈ T.base}
  let e := coordinateMetricFrame g α
  let Y (t : ℝ) (v : E) := expMap (g t) y (orthonormalFrameVector b e (t, y) v)
  let F (q : ℝ × E) := normalCoordinateDensity b e g (q.1, y) q.2 * a q.1 (Y q.1 q.2)
  let B (t : ℝ) (v : E) := (Metric.closedBall (0 : E) R).indicator (fun w => F (t, w)) v
  have hA : IsOpen A := T.isOpen_base.preimage (continuous_id.prodMk continuous_const)
  have hYc : ContinuousOn (fun q : ℝ × E => Y q.1 q.2) (A ×ˢ Metric.ball 0 T.radius) :=
    T.smooth_map.continuousOn.comp (f := fun q : ℝ × E => ((q.1, y), q.2))
      ((continuous_fst.prodMk continuous_const).prodMk continuous_snd).continuousOn
      (fun _ hq => hq)
  have hDc : ContinuousOn (fun q : ℝ × E => normalCoordinateDensity b e g (q.1, y) q.2)
      (A ×ˢ Metric.ball 0 T.radius) :=
    T.smooth_density.continuousOn.comp (f := fun q : ℝ × E => ((q.1, y), q.2))
    ((continuous_fst.prodMk continuous_const).prodMk continuous_snd).continuousOn
    (fun _ hq => hq)
  have hFc : ContinuousOn F (A ×ˢ Metric.ball 0 T.radius) := hDc.mul
    (ha.comp (f := fun q : ℝ × E => (q.1, Y q.1 q.2)) (continuousOn_fst.prodMk hYc)
      (fun _ hq => ⟨hq.1, mem_univ _⟩))
  have hFz : ∀ t ∈ A, ∀ v ∈ Metric.ball (0 : E) T.radius, R < ‖v‖ → F (t, v) = 0 := by
    intro t ht v hv hRv
    have hvR : Y t v ∉ riemannianClosedBallOf (g t) y R := by
      change ¬ riemannianEDistOf (g t) y (Y t v) ≤ ENNReal.ofReal R
      rw [T.radial_distance (t, y) ht v hv]
      exact not_le.mpr ((ENNReal.ofReal_lt_ofReal_iff (hR.trans hRv)).mpr hRv)
    simp only [F, hz t ht (Y t v) hvR, mul_zero]
  have hBc : ContinuousOn (fun q : ℝ × E => B q.1 q.2) (A ×ˢ univ) :=
    continuousOn_closedBall_fiber_indicator hA hRr F hFc hFz
  have hrep (t : ℝ) (ht : t ∈ A) (hst : s < t) :
      Integrable (fun x => gaussianPhase (Module.finrank ℝ E) (t - s)
        ((riemannianEDistOf (g t) x y).toReal ^ 2) * a t x)
        (riemannianVolumeMeasure (I := I) (M := M) (g t)) ∧
      (∫ x, gaussianPhase (Module.finrank ℝ E) (t - s)
        ((riemannianEDistOf (g t) x y).toReal ^ 2) * a t x
        ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) =
        gaussianSpatialAverage (t - s) (B t) := by
    obtain ⟨Ψ, hsrc, htgt, hΨ⟩ := T.slice (t, y) ht
    exact normalGaussian_slice_integrable_and_representation b e g (t, y)
      (sub_pos.mpr hst) hR.le hRr Ψ hsrc htgt hΨ (T.radial_distance (t, y) ht)
      (a t) ((ha.comp_continuous (f := fun x : M => (t, x))
        (continuous_const.prodMk continuous_id) (fun _ => ⟨ht, mem_univ _⟩)).continuousOn)
      (hz t ht)
  refine ⟨fun t ht hst => (hrep t ht hst).1, ?_⟩
  obtain ⟨δ, hδ, hδA⟩ := Metric.mem_nhds_iff.mp (hA.mem_nhds hsy)
  have htimes (h : ℝ) (hh : h ∈ Icc (0 : ℝ) (δ / 2)) : s + h ∈ A := by
    apply hδA
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_nonneg hh.1]
    linarith [hh.2]
  have hlimit := gaussianSpatialAverage_tendsto_nhdsGT_of_continuousOn
    (by linarith : 0 < δ / 2) (fun h v => B (s + h) v)
    (hBc.comp (f := fun q : ℝ × E => (s + q.1, q.2))
      ((continuous_const.add continuous_fst).prodMk continuous_snd).continuousOn
      (fun q hq => ⟨htimes q.1 hq.1, mem_univ _⟩)) (isCompact_closedBall (0 : E) R)
    (fun h _ v hv => indicator_of_notMem hv _)
  have hzero : B (s + 0) 0 = a s y := by
    have h0 : (0 : E) ∈ Metric.closedBall (0 : E) R := Metric.mem_closedBall_self hR.le
    simp only [add_zero, B, indicator_of_mem h0, F]
    rw [show normalCoordinateDensity b e g (s, y) 0 = 1 from T.density_zero (s, y) hsy,
      one_mul]
    have hY0 : Y s 0 = y := by
      dsimp only [Y]
      simp only [orthonormalFrameVector, inner_zero_right, zero_smul, Finset.sum_const_zero]
      exact expMap_zero (I := I) (g s) y
    rw [hY0]
  rw [hzero] at hlimit
  have hsub : Tendsto (fun t : ℝ => t - s) (𝓝[>] s) (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc : Continuous (fun t : ℝ => t - s) := continuous_id.sub continuous_const
      simpa only [sub_self] using (hc.tendsto s).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change 0 < t - s
      exact sub_pos.mpr ht
  apply (hlimit.comp hsub).congr'
  filter_upwards [self_mem_nhdsWithin,
    (show ∀ᶠ t in 𝓝 s, t ∈ A from hA.mem_nhds hsy).filter_mono nhdsWithin_le_nhds]
    with t hst ht
  simpa only [Function.comp_def, show s + (t - s) = t by ring] using (hrep t ht hst).2.symm

end HeatParametrix
