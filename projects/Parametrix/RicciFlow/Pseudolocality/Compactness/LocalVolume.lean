/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Comparison.ExponentialVolumeLowerBound
import RicciFlow.Geometry.Comparison.VolumePropagation
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Defs

/-! # Uniform local volume from base injectivity on expanding controlled balls -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.CheegerGromovCompactness RicciFlow.Geometry.Comparison
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.Pseudolocality.Compactness
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- The exact dimension/K/j radius and mass propagate uniformly to every
center of a fixed inner ball. Only curvature on B(p,2L+1) is required. -/
theorem uniform_local_volume_lower_of_base_injectivity
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    {K j L : ℝ} (hK : 0 ≤ K) (hj : 0 < j) (hL : 0 < L)
    (g : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete g) (p : M)
    (hInj : ENNReal.ofReal j ≤ intrinsicInjectivityRadiusOf g hcomplete p)
    (hcurv : ∀ y ∈ riemannianBallOf g p (2 * L + 1),
      Real.sqrt (Tensor0SBundle.normSq0S g y 4 (metricRm04At g y)) ≤ K) :
    let rho := localVolumeRadius (Module.finrank ℝ E) K j hK
    let v0 := intrinsicBallVolumeCoeff (Module.finrank ℝ E) * rho ^ Module.finrank ℝ E
    let kappa := localVolumePropagationConstant (Module.finrank ℝ E) K L rho v0
    0 < rho ∧ rho ≤ 1 ∧ 0 < v0 ∧ 0 < kappa ∧
      ∀ x ∈ riemannianBallOf g p L, ∀ r ∈ Ioc 0 (min 1 (L + rho)),
      ENNReal.ofReal (kappa * r ^ Module.finrank ℝ E) ≤
        riemannianVolumeMeasure (I := I) (M := M) g (riemannianBallOf g x r) := by
  have hunit : ∀ y ∈ riemannianBallOf g p 1,
      Real.sqrt (Tensor0SBundle.normSq0S g y 4 (metricRm04At g y)) ≤ K := by
    intro y hy
    exact hcurv y (hy.trans_le (ENNReal.ofReal_le_ofReal (by linarith)))
  obtain ⟨hrho, hrho1, hv0, hbase⟩ :=
    base_ball_volume_lower_bound_of_injectivity hK hj g hcomplete p hunit hInj
  obtain ⟨hkappa, hbound⟩ := volume_lower_on_inner_ball_of_base_volume g hcomplete p
    hK hL hrho hrho1 hv0 hbase hcurv
  exact ⟨hrho, hrho1, hv0, hkappa, hbound⟩

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

/-- For each fixed inner radius, one positive coefficient works for every
sufficiently late pointed metric and every center and allowed small radius.
All constants are chosen before the sequence index. -/
theorem eventually_uniform_local_volume_lower
    (P : ℕ → PointedRiemannianManifold.{u, uE, uH} I)
    (hcomplete : ∀ i, RiemannianMetricComplete (P i).metric)
    {K j L : ℝ} (hK : 0 ≤ K) (hj : 0 < j) (hL : 0 < L)
    (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hInj : ∀ i, ENNReal.ofReal j ≤
      intrinsicInjectivityRadiusOf (P i).metric (hcomplete i) (P i).basepoint)
    (hcurv : ∀ i, ∀ y ∈ riemannianBallOf (P i).metric (P i).basepoint (R i),
      Real.sqrt (Tensor0SBundle.normSq0S (P i).metric y 4
        (metricRm04At (P i).metric y)) ≤ K) :
    let rho := localVolumeRadius (Module.finrank ℝ E) K j hK
    let v0 := intrinsicBallVolumeCoeff (Module.finrank ℝ E) * rho ^ Module.finrank ℝ E
    let kappa := localVolumePropagationConstant (Module.finrank ℝ E) K L rho v0
    0 < rho ∧ rho ≤ 1 ∧ 0 < v0 ∧ 0 < kappa ∧
      ∀ᶠ i in atTop, ∀ x ∈ riemannianBallOf (P i).metric (P i).basepoint L,
      ∀ r ∈ Ioc 0 (min 1 (L + rho)), ENNReal.ofReal (kappa * r ^ Module.finrank ℝ E) ≤
        riemannianVolumeMeasure (I := I) (M := (P i).M) (P i).metric
          (riemannianBallOf (P i).metric x r) := by
  obtain ⟨hrho, hrho1, _⟩ := localVolumeRadius_bounds (Module.finrank ℝ E) hK hj
  have hv0 := mul_pos (intrinsicBallVolumeCoeff_pos (Module.finrank ℝ E))
    (pow_pos hrho (Module.finrank ℝ E))
  refine ⟨hrho, hrho1, hv0,
    localVolumePropagationConstant_pos _ K (add_pos hL hrho) hv0, ?_⟩
  filter_upwards [hR.eventually_ge_atTop (2 * L + 1)] with i hi
  have hlocal : ∀ y ∈ riemannianBallOf (P i).metric (P i).basepoint (2 * L + 1),
      Real.sqrt (Tensor0SBundle.normSq0S (P i).metric y 4
        (metricRm04At (P i).metric y)) ≤ K := by
    intro y hy
    exact hcurv i y (hy.trans_le (ENNReal.ofReal_le_ofReal hi))
  exact (uniform_local_volume_lower_of_base_injectivity hK hj hL
    (P i).metric (hcomplete i) (P i).basepoint (hInj i) hlocal).2.2.2.2

end RicciFlow.Pseudolocality.Compactness
