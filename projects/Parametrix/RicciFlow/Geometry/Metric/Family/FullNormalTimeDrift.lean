/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.NormalTimeDriftTransport
import RicciFlow.Geometry.Metric.Family.FullNormalNeighborhood

/-! # Actual normal time drift on a common finite closed-slab normal atlas -/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped Topology ContDiff Manifold
open DifferentialGeometry
open RicciFlow.Geometry.Exponential
namespace RicciFlow.Geometry.Metric.Family
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ}

/-- The retained frame domain is intersected with the same genuine smooth
metric collar and the same open domain of the original normal inverse. -/
def FullNormalNeighborhood.driftDomain (d : FullNormalNeighborhood g a b)
    (p : Icc a b ×ˢ (univ : Set M)) : Set (ℝ × M) :=
  (d.atlas.domain p ∩ d.geometry.base) ∩ (Ioo (a - d.collar) (b + d.collar) ×ˢ univ)

omit [I.Boundaryless] in
/-- Every retained drift domain is open in time and pole. -/
theorem FullNormalNeighborhood.driftDomain_open (d : FullNormalNeighborhood g a b)
    (p : Icc a b ×ˢ (univ : Set M)) : IsOpen (d.driftDomain p) :=
  ((d.atlas.domain_open p).inter d.geometry.base_open).inter (isOpen_Ioo.prod isOpen_univ)

omit [I.Boundaryless] in
/-- The same finite centers cover the entire original closed slab by domains
on which the moving inverse and actual Jacobian are both defined. -/
theorem FullNormalNeighborhood.driftDomain_cover (d : FullNormalNeighborhood g a b)
    {q : ℝ × M} (hq : q ∈ Icc a b ×ˢ (univ : Set M)) :
    ∃ p ∈ d.atlas.centers, q ∈ d.driftDomain p := by
  obtain ⟨p, hp, hqs, hqc⟩ := d.atlas.cover q hq
  have hqd := d.atlas.core_domain p (interior_subset hqc)
  rw [(extChartAt (𝓘(ℝ, ℝ).prod I) p.1).left_inv hqs] at hqd
  exact ⟨p, hp, ⟨⟨hqd, d.geometry.slab_subset hq⟩,
    ⟨⟨by linarith [hq.1.1, d.collar_pos], by linarith [hq.1.2, d.collar_pos]⟩, mem_univ _⟩⟩⟩

omit [I.Boundaryless] in
/-- Each retained frame constructs the actual drift and explicit leading
amplitude on the same four-radius normal ball. -/
theorem FullNormalNeighborhood.exists_driftChart (d : FullNormalNeighborhood g a b)
    (p : Icc a b ×ˢ (univ : Set M)) :
    Nonempty (NormalTimeDriftChart
      (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
      d.extension (d.atlas.frame p) (d.driftDomain p) (4 * d.geometry.radius)) := by
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let e : E ≃L[ℝ] F := ContinuousLinearEquiv.ofFinrankEq (by simp [F])
  obtain ⟨n⟩ := exists_original_moving_normal_chart e (stdOrthonormalBasis ℝ F)
    d.extension d.geometry (d.driftDomain_open p) (fun _ h => h.1.2)
    (d.extension_smooth.mono (fun _ h => h.2)) (d.atlas.frame p)
    (fun i => ((d.atlas.frame_spec p).frame_smooth i).mono (fun _ h => h.1.1))
    (fun q h => (d.atlas.frame_spec p).orthonormal q h.1.1)
  refine ⟨⟨d.driftDomain_open p, mul_pos (by norm_num) d.geometry.radius_pos, n, ?_, ?_⟩⟩
  · exact (d.atlas.frame_spec p).density_smooth.mono
      (fun _ h => ⟨h.1.1.1, Metric.ball_subset_ball d.common_radius.le h.2⟩)
  · exact fun q h => (d.atlas.frame_spec p).density_zero q h.1.1

/-- A single actual atlas is chosen from the original local metric hypothesis
before any point, test function or radial direction is supplied. -/
theorem exists_full_normal_time_drift [NeZero (Module.finrank ℝ E)] [CompactSpace M]
    (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ} (hab : a ≤ b)
    (hg : LocallySmoothOn g (Icc a b)) :
    ∃ d : FullNormalNeighborhood g a b, ∀ p : Icc a b ×ˢ (univ : Set M),
      Nonempty (NormalTimeDriftChart
        (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
        d.extension (d.atlas.frame p) (d.driftDomain p) (4 * d.geometry.radius)) := by
  obtain ⟨d⟩ := exists_full_normal_neighborhood g hab hg
  exact ⟨d, d.exists_driftChart⟩

end RicciFlow.Geometry.Metric.Family
