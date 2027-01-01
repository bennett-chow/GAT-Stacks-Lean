/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.OriginalNormalFrameInverse
import RicciFlow.Geometry.Metric.Family.NormalFrameTube
import RicciFlow.Geometry.Manifold.MovingCoordinateVelocity
import RicciFlow.Geometry.Manifold.MovingCoordinateSquaredNorm

/-! # Actual moving normal-coordinate drift in the original manifold model -/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped Topology ContDiff Manifold ENNReal InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open RicciFlow.Geometry.Exponential RicciFlow.Geometry.Manifold
namespace RicciFlow.Geometry.Metric.Family
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A genuine moving graph of the actual original exponential, retaining the
exact normal ball, squared-distance identity and original geometric point. -/
structure OriginalMovingNormalChart
    (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (g : ℝ → SmoothRiemannianMetric I M)
    (f : Fin (Module.finrank ℝ F) → ∀ p : ℝ × M, TangentSpace I p.2)
    (A : Set (ℝ × M)) (r : ℝ) where
  /-- The actual normal-coordinate graph and its smooth inverse. -/
  moving : MovingCoordinateChart (I := I)
    (fun q : (ℝ × M) × F => originalNormalMap b f g q.1 q.2)
  source_eq : moving.graph.source = A ×ˢ Metric.ball 0 r
  target_eq : moving.graph.target =
    {q | (q.1, q.2.1) ∈ A ∧ q.2.2 ∈ riemannianBallOf (g q.1) q.2.1 r}
  distance_smooth : ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞
    (normalDistanceSq g) moving.graph.target
  distance_identity : EqOn (normalDistanceSq g ∘ moving.graph)
    (fun q : (ℝ × M) × F => ‖q.2‖ ^ 2) moving.graph.source
  orthonormal : ∀ p ∈ A, ∀ i j,
    (g p.1).inner p.2 (f i p) (f j p) = if i = j then 1 else 0
  domain : ∀ q ∈ moving.graph.source,
    originalNormalVector b f q.1 q.2 ∈ expDomain (g q.1.1) q.1.2

/-- A produced original normal graph and actual smooth orthonormal frame
construct the true moving inverse. No time derivative or drift law is an input. -/
theorem exists_original_moving_normal_chart (e : E ≃L[ℝ] F)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (g : ℝ → SmoothRiemannianMetric I M) {a c : ℝ} (d : UniformNormalGeometry g a c)
    {A : Set (ℝ × M)} (hA : IsOpen A) (hAd : A ⊆ d.base)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) A)
    (f : Fin (Module.finrank ℝ F) → ∀ p : ℝ × M, TangentSpace I p.2)
    (hf : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun p => (⟨p.2, f i p⟩ : TangentBundle I M)) A)
    (horth : ∀ p ∈ A, ∀ i j, (g p.1).inner p.2 (f i p) (f j p) = if i = j then 1 else 0) :
    Nonempty (OriginalMovingNormalChart b g f A (4 * d.radius)) := by
  obtain ⟨Φ, hS, hT, hY, _⟩ := exists_original_joint_normal_frame_diffeomorph e b g hA hAd
    hg f hf horth (4 * d.radius) d.graph d.source_eq d.graph_eq
  let D : MovingCoordinateChart (I := I)
      (fun q : (ℝ × M) × F => originalNormalMap b f g q.1 q.2) := ⟨Φ, hY⟩
  have htgt : D.graph.target =
      {q | (q.1, q.2.1) ∈ A ∧ q.2.2 ∈ riemannianBallOf (g q.1) q.2.1 (4 * d.radius)} := by
    rw [show D.graph = Φ from rfl, hT, d.target_eq]
    ext q
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hAd h.1, h.2⟩, h.1⟩⟩
  refine ⟨⟨D, hS, htgt, d.distance_smooth.mono ?_, ?_, horth, ?_⟩⟩
  · intro q hq
    rw [htgt] at hq
    rw [d.target_eq]
    exact ⟨hAd hq.1, hq.2⟩
  · intro q hq
    have hq' : q ∈ A ×ˢ Metric.ball 0 (4 * d.radius) := by
      rwa [show D.graph = Φ from rfl, hS] at hq
    have hd := d.frame_radial_distance (b := b) f q.1 (hAd hq'.1) (horth q.1 hq'.1)
      (by simpa only [Metric.mem_ball, dist_zero_right] using hq'.2)
    change normalDistanceSq g (D.graph.toFun q) = ‖q.2‖ ^ 2
    rw [D.graph_eq]
    dsimp only [normalDistanceSq]
    rw [hd, ENNReal.toReal_ofReal (norm_nonneg _)]
  · intro q hq
    have hq' : q ∈ A ×ˢ Metric.ball 0 (4 * d.radius) := by
      rwa [show D.graph = Φ from rfl, hS] at hq
    apply d.domain (q.1.1, ⟨q.1.2, originalNormalVector b f q.1 q.2⟩)
    rw [d.source_eq]
    refine ⟨hAd hq'.1, ?_⟩
    change Real.sqrt ((g q.1.1).inner q.1.2 (originalNormalVector b f q.1 q.2)
      (originalNormalVector b f q.1 q.2)) < 4 * d.radius
    rw [originalNormalVector_inner b f g q.1 (horth q.1 hq'.1),
      real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    simpa only [Metric.mem_ball, dist_zero_right] using hq'.2

variable {b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F}
  {g : ℝ → SmoothRiemannianMetric I M}
  {f : Fin (Module.finrank ℝ F) → ∀ p : ℝ × M, TangentSpace I p.2}
  {A : Set (ℝ × M)} {r : ℝ}

omit [FiniteDimensional ℝ F] in
/-- The actual normal time drift is smooth on the genuine open normal domain. -/
theorem OriginalMovingNormalChart.drift_smooth (d : OriginalMovingNormalChart b g f A r) :
    ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, F)) 𝓘(ℝ, F) ∞ d.moving.drift
      (A ×ˢ Metric.ball 0 r) := by
  rw [← d.source_eq]
  exact d.moving.drift_smooth

omit [FiniteDimensional ℝ F] in
/-- The original exponential fixes its center at all metric times, so its
actual moving-coordinate drift vanishes at the radial origin. -/
theorem OriginalMovingNormalChart.drift_zero [I.Boundaryless]
    [T2Space (TangentBundle I M)] (d : OriginalMovingNormalChart b g f A r)
    (hA : IsOpen A) (hr : 0 < r) {p : ℝ × M} (hp : p ∈ A) : d.moving.drift (p, 0) = 0 := by
  apply d.moving.drift_zero hA (fun z hz => ?_) hp
  refine ⟨?_, ?_⟩
  · rw [d.source_eq]
    exact ⟨hz, Metric.mem_ball_self hr⟩
  · simp only [originalNormalMap, inner_zero_right, zero_smul, Finset.sum_const_zero]
    exact expMap_zero (g z.1) z.2

omit [FiniteDimensional ℝ F] in
/-- The exact fixed-geometric-point derivative of actual squared distance
contains the signed drift contribution, including at the radial origin. -/
theorem OriginalMovingNormalChart.distance_time_derivative
    (d : OriginalMovingNormalChart b g f A r) {p : ℝ × M} (hp : p ∈ A)
    {v : F} (hv : v ∈ Metric.ball 0 r) :
    deriv (fun t => normalDistanceSq g (t, p.2, originalNormalMap b f g p v)) p.1 =
      -2 * ⟪v, d.moving.drift (p, v)⟫_ℝ :=
by
  have hq : (p, v) ∈ d.moving.graph.source := by
    rw [d.source_eq]
    exact ⟨hp, hv⟩
  exact d.moving.squared_norm_time_derivative d.distance_smooth d.distance_identity hq

end RicciFlow.Geometry.Metric.Family
