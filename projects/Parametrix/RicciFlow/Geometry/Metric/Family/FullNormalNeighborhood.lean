/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.NormalFrameTube
import RicciFlow.Geometry.Metric.Family.NormalDistanceBounds
import RicciFlow.Geometry.Metric.Family.UniformNormalRestriction
import RicciFlow.Geometry.Metric.Family.Extension

/-! # The full original closed-slab normal-neighborhood construction -/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped Topology ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open RicciFlow.Geometry.Exponential
namespace RicciFlow.Geometry.Metric.Family
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- One actual coefficient extension, normal inverse, and finite normal-frame
atlas. The common scale is chosen before every derivative order and test point. -/
structure FullNormalNeighborhood (g : ℝ → SmoothRiemannianMetric I M) (a b : ℝ) where
  /-- The open time collar width. -/
  collar : ℝ
  collar_pos : 0 < collar
  /-- The actual metric extension used for ordinary endpoint derivatives. -/
  extension : ℝ → SmoothRiemannianMetric I M
  extension_smooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun p : ℝ × M => (⟨p.2, (extension p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
    (Ioo (a - collar) (b + collar) ×ˢ univ)
  extension_eq : ∀ t ∈ Icc a b, extension t = g t
  /-- The actual exponential and logarithm in the original tangent model. -/
  geometry : UniformNormalGeometry extension a b
  /-- Actual normal Jacobians in finitely many original local frames. -/
  atlas : FiniteOriginalNormalAtlas
    (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) extension a b
  common_radius : 4 * geometry.radius < atlas.radius

variable [NeZero (Module.finrank ℝ E)] [CompactSpace M]

/-- The original local coefficient hypothesis constructs the complete normal
neighborhood and Jacobian atlas. No injectivity radius, inverse, distance identities,
derivative bounds, or inner product on the original model are assumptions. -/
theorem exists_full_normal_neighborhood
    (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ} (hab : a ≤ b)
    (hg : LocallySmoothOn g (Icc a b)) : Nonempty (FullNormalNeighborhood g a b) := by
  obtain ⟨ε, hε, G, hG, he⟩ := exists_contMDiffOn_metric_family_extension a b hab g hg
  have hJ : Icc a b ⊆ Ioo (a - ε) (b + ε) := fun t ht => by
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨d⟩ := exists_uniformNormalGeometry G isOpen_Ioo hG hJ
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let e : E ≃L[ℝ] F := ContinuousLinearEquiv.ofFinrankEq (by simp [F])
  obtain ⟨A⟩ := exists_finite_original_normal_atlas e (stdOrthonormalBasis ℝ F) G
    isOpen_Ioo hG hJ
  let r := min d.radius (A.radius / 8)
  have hr : 0 < r := lt_min d.radius_pos (div_pos A.radius_pos (by norm_num))
  have hrd : r ≤ d.radius := min_le_left _ _
  have hrA : 4 * r < A.radius := by
    have hh : r ≤ A.radius / 8 := min_le_right _ _
    linarith [A.radius_pos]
  exact ⟨⟨ε, hε, G, hG, he, d.restrictRadius r hr hrd, A, hrA⟩⟩

variable {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ}

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompactSpace M] in
/-- On every original closed-slab time, the retained exponential graph is
exactly that of the original metric, including both endpoint faces. -/
theorem FullNormalNeighborhood.exponential_eq (d : FullNormalNeighborhood g a b)
    {t : ℝ} (ht : t ∈ Icc a b) (y : M) (v : TangentSpace I y) :
    d.geometry.graph.toFun (t, ⟨y, v⟩) = (t, y, expMap (g t) y v) := by
  rw [d.geometry.graph_eq]
  change (t, y, expMap (d.extension t) y v) = _
  rw [d.extension_eq t ht]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompactSpace M] in
/-- Squared distance on the closed slab is the original metric quantity. -/
theorem FullNormalNeighborhood.distance_eq (d : FullNormalNeighborhood g a b)
    {t : ℝ} (ht : t ∈ Icc a b) (y x : M) :
    normalDistanceSq d.extension (t, y, x) = normalDistanceSq g (t, y, x) := by
  simp only [normalDistanceSq, d.extension_eq t ht]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
/-- Fixed-geometric-point time differentiation on the chosen extension obeys
one quadratic bound at every closed-slab time, including the diagonal and endpoints. -/
theorem FullNormalNeighborhood.time_derivative_bound (d : FullNormalNeighborhood g a b) :
    ∃ C > 0, ∀ t ∈ Icc a b, ∀ y x : M,
      x ∈ riemannianBallOf (g t) y (4 * d.geometry.radius) →
      HasDerivAt (fun s => normalDistanceSq d.extension (s, y, x))
        (deriv (fun s => normalDistanceSq d.extension (s, y, x)) t) t ∧
      |deriv (fun s => normalDistanceSq d.extension (s, y, x)) t| ≤
        C * normalDistanceSq g (t, y, x) := by
  have hlu : Icc (a - d.collar / 2) (b + d.collar / 2) ⊆
      Ioo (a - d.collar) (b + d.collar) := by
    intro t ht
    exact ⟨by linarith [ht.1, d.collar_pos], by linarith [ht.2, d.collar_pos]⟩
  have hs : Icc a b ⊆ Ioo (a - d.collar / 2) (b + d.collar / 2) := by
    intro t ht
    exact ⟨by linarith [ht.1, d.collar_pos], by linarith [ht.2, d.collar_pos]⟩
  obtain ⟨C, hC, hb⟩ := d.geometry.time_derivative_bound isOpen_Ioo d.extension_smooth hlu hs
  refine ⟨C, hC, ?_⟩
  intro t ht y x hx
  have hh := hb t ht y x (by simpa only [d.extension_eq t ht] using hx)
  simpa only [d.distance_eq ht] using hh

end RicciFlow.Geometry.Metric.Family
