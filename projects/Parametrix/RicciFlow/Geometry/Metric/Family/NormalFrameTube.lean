/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.CompactNormalDisk
import RicciFlow.Geometry.Metric.Family.FiniteNormalDensityBounds
import RicciFlow.Geometry.Exponential.OriginalNormalFrameAlgebra

/-! # Actual finite-frame coordinates cover the full closed normal tube -/

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold
open scoped Topology ContDiff Manifold ENNReal InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open RicciFlow.Geometry.Exponential
namespace RicciFlow.Geometry.Metric.Family
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F}
  {g : ℝ → SmoothRiemannianMetric I M} {a c : ℝ}

omit [FiniteDimensional ℝ F] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
/-- Every orthonormal-frame normal vector in the common disk has exactly
its Euclidean norm as the actual geometric distance. -/
theorem UniformNormalGeometry.frame_radial_distance (d : UniformNormalGeometry g a c)
    (f : Fin (Module.finrank ℝ F) → ∀ p : ℝ × M, TangentSpace I p.2)
    (p : ℝ × M) (hp : p ∈ d.base)
    (hf : ∀ i j, (g p.1).inner p.2 (f i p) (f j p) = if i = j then 1 else 0)
    {v : F} (hv : ‖v‖ < 4 * d.radius) :
    riemannianEDistOf (g p.1) p.2 (originalNormalMap b f g p v) = ENNReal.ofReal ‖v‖ := by
  let q : ℝ × TangentBundle I M := (p.1, ⟨p.2, originalNormalVector b f p v⟩)
  have hnorm : Real.sqrt ((g p.1).inner p.2 (originalNormalVector b f p v)
      (originalNormalVector b f p v)) = ‖v‖ := by
    rw [originalNormalVector_inner b f g p hf, real_inner_self_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg _)]
  have hq : q ∈ d.graph.source := by
    rw [d.source_eq]
    refine ⟨hp, ?_⟩
    change Real.sqrt ((g p.1).inner p.2 (originalNormalVector b f p v)
      (originalNormalVector b f p v)) < 4 * d.radius
    rwa [hnorm]
  have hd := d.radial_distance q hq
  change riemannianEDistOf (g p.1) p.2 (originalNormalMap b f g p v) =
    ENNReal.ofReal (Real.sqrt ((g p.1).inner p.2 (originalNormalVector b f p v)
      (originalNormalVector b f p v))) at hd
  rwa [hnorm] at hd

omit [I.Boundaryless] in
/-- The actual logarithm supplies bounded frame coordinates for every point
of the full smaller closed tube. The chosen finite base cores cover all poles
and both time endpoints, and the map is the original exponential. -/
theorem UniformNormalGeometry.closedTube_frame_cover (d : UniformNormalGeometry g a c)
    (A : FiniteOriginalNormalAtlas b g a c) (e : E ≃L[ℝ] F)
    {R : ℝ} (hR : 0 ≤ R) (hRd : R < 4 * d.radius)
    {q : ℝ × (M × M)} (hq : q ∈ d.closedTube R) :
    ∃ p ∈ A.centers, ∃ z ∈ A.core p, ∃ v ∈ Metric.closedBall (0 : F) R,
      (extChartAt (𝓘(ℝ, ℝ).prod I) p.1).symm z = (q.1, q.2.1) ∧
      originalNormalMap b (A.frame p) g (q.1, q.2.1) v = q.2.2 := by
  obtain ⟨p, hp, hsrc, hcore⟩ := A.cover (q.1, q.2.1) ⟨hq.1, mem_univ _⟩
  let z := extChartAt (𝓘(ℝ, ℝ).prod I) p.1 (q.1, q.2.1)
  have hz : z ∈ A.core p := interior_subset hcore
  have hez : (extChartAt (𝓘(ℝ, ℝ).prod I) p.1).symm z = (q.1, q.2.1) :=
    (extChartAt (𝓘(ℝ, ℝ).prod I) p.1).left_inv hsrc
  have hdom : (q.1, q.2.1) ∈ A.domain p := hez ▸ A.core_domain p hz
  have horth := (A.frame_spec p).orthonormal (q.1, q.2.1) hdom
  have ht : q ∈ d.graph.target := d.closedTube_subset hR hRd hq
  let v := originalNormalCoordinates b (A.frame p) g (q.1, q.2.1) (d.log q)
  have hv : originalNormalVector b (A.frame p) (q.1, q.2.1) v = d.log q :=
    originalNormalVector_coordinates e b (A.frame p) g (q.1, q.2.1) horth (d.log q)
  have hnorm : normalDistanceSq g q = ‖v‖ ^ 2 := by
    rw [d.distance_sq_log ht, ← hv, originalNormalVector_inner b (A.frame p) g
      (q.1, q.2.1) horth, real_inner_self_eq_norm_sq]
  have hreal : (riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal = ‖v‖ := by
    dsimp only [normalDistanceSq] at hnorm
    nlinarith [ENNReal.toReal_nonneg (a := riemannianEDistOf (g q.1) q.2.1 q.2.2), norm_nonneg v]
  refine ⟨p, hp, z, hz, v, ?_, hez, ?_⟩
  · change dist v 0 ≤ R
    rw [dist_zero_right, ← hreal]
    exact ENNReal.toReal_le_of_le_ofReal hR hq.2
  · change expMap (g q.1) q.2.1 (originalNormalVector b (A.frame p) (q.1, q.2.1) v) = _
    rw [hv]
    exact (d.inverse_coordinates ht).2.2

end RicciFlow.Geometry.Metric.Family
