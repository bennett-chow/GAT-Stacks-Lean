/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.UniformGeodesicAveragingKernel
import RicciFlow.Geometry.Exponential.ShortGeodesicKernelSupport
import RicciFlow.Analysis.Integration.NormalizedDistanceKernel
import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper

/-! # Smooth distance averages on complete bounded-curvature manifolds -/
set_option autoImplicit false
noncomputable section
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace
open Set Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Geometry.Exponential RicciFlow.Analysis.Integration
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Metric
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]

/-- A complete bounded-curvature metric in every positive dimension admits an
actual smooth distance approximation with uniform differential and two-sided
Hessian bounds. The averaging kernel and all its estimates are constructed. -/
theorem exists_smooth_distance_average_bounded_hessian
    (g : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete g)
    {B : ℝ} (hB : 0 ≤ B)
    (hRm : ∀ y : M, Real.sqrt (Tensor0SBundle.normSq0S (I := I) g y 4
      (DifferentialGeometry.Geometry.Curvature.metricRm04At (I := I) g y)) ≤ B)
    (p : M) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ F : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ F ∧
      (∀ x, |F x - (riemannianEDistOf g p x).toReal| ≤ 1) ∧
      (∀ x (v : TangentSpace I x),
        |mvfderiv I F x v| ≤ C * Real.sqrt (g.inner x v v) ∧
        |hessFun g F x v v| ≤ C * g.inner x v v) := by
  let : Nonempty M := ⟨p⟩
  let : ConnectedSpace M := ⟨inferInstance⟩
  let : IsManifold I 1 M := IsManifold.of_le (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : CompleteSpace M := hcomplete.complete
  let : MetricSpace M := HopfRinow.riemMetricSpace (I := I) (M := M)
  have hg : IsMetricNorm g := fun x v =>
    tensor0SBundle_enorm_eq_riemannianBundle_enorm g x v
  let : ProperSpace M := HopfRinow.properSpace_riemMetric hcomplete.complete g hg
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  obtain ⟨r, m, C, D₁, D₂, hr, hr1, hm, hC, hD₁, hD₂, hk, _, hprops, hd⟩ :=
    exists_uniform_geodesic_averaging_kernel g hg hB hRm
  let k : M × M → ℝ := fun z => shortGeodesicKernel g hg r z.1 z.2
  let L : M × M → ℝ := fun z => shortGeodesicKernel g hg (2 * r) z.1 z.2
  choose hki hmN _ hLi hLC hkn _ hks using hprops
  have hdist (a b : M) : dist a b = (riemannianEDist I a b).toReal :=
    HopfRinow.riemMetric_dist_eq a b
  have hs (a b : M) (hab : k (a, b) ≠ 0) : dist a b ≤ r / 2 := by
    rw [hdist]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hks a b hab)).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hsL (a b : M) (hab : L (a, b) ≠ 0) : dist a b ≤ r := by
    have h := shortGeodesicKernel_support_distance g hg (by positivity : 0 < 2 * r) a b hab
    have he : 2 * r / 2 = r := by ring
    rw [he] at h
    rw [hdist]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hr.le)
  obtain ⟨hF, hb⟩ := normalized_distance_kernel_bounds g μ k L hk
    (by positivity : 0 ≤ r / 2) hr.le hm hC.le hD₁ hD₂
    (fun x => ⟨hki x, hmN x⟩) (fun x => ⟨hLi x, hLC x⟩) hkn hs hsL hd p
  let F := fun x => (∫ y, dist p y * k (x, y) ∂μ) / (∫ y, k (x, y) ∂μ)
  let C₁ := ((r + r / 2) * D₁ * C) / m
  let C₂ := (((r + r / 2) * D₂ * C + 2 * (D₁ * C) * C₁) / m)
  refine ⟨max 1 (max C₁ C₂), le_max_left _ _, F, hF, ?_, ?_⟩
  · intro x
    have he : (riemannianEDistOf g p x).toReal = dist p x := by
      rw [riemannianEDistOf_eq_riemannianEDist g hg, hdist]
    rw [he]
    exact (hb x).1.trans (by linarith)
  · intro x v
    exact ⟨((hb x).2 v).1.trans (mul_le_mul_of_nonneg_right
      ((le_max_left C₁ C₂).trans (le_max_right 1 (max C₁ C₂))) (Real.sqrt_nonneg _)),
      ((hb x).2 v).2.trans (mul_le_mul_of_nonneg_right
        ((le_max_right C₁ C₂).trans (le_max_right 1 (max C₁ C₂)))
        (metric_inner_self_nonneg g x v))⟩

end RicciFlow.Geometry.Metric
