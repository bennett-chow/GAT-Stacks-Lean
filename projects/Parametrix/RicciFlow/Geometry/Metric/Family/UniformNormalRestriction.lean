/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.UniformNormalGeometry

/-! # Restricting the same actual normal graph to a common smaller radius -/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped Topology ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison (gBall)
namespace RicciFlow.Geometry.Metric.Family
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ}

/-- The actual radial norm is continuous on the retained exponential source,
as a consequence of its squared-distance identity. -/
theorem UniformNormalGeometry.norm_continuousOn (d : UniformNormalGeometry g a b) :
    ContinuousOn (fun q : ℝ × TangentBundle I M =>
      Real.sqrt ((g q.1).inner q.2.proj q.2.snd q.2.snd)) d.graph.source := by
  have hc := (d.distance_smooth.continuousOn.comp d.graph.contMDiffOn_toFun.continuousOn
    (fun _ h => d.graph.map_source h)).sqrt
  apply hc.congr
  intro q hq
  change Real.sqrt ((g q.1).inner q.2.proj q.2.snd q.2.snd) =
    Real.sqrt (normalDistanceSq g (d.graph.toFun q))
  rw [d.graph_eq, normalDistanceSq, d.radial_distance q hq,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sqrt_sq (Real.sqrt_nonneg _)]

/-- A smaller radius restricts the existing inverse graph, preserving its
actual exponential, exact distance-ball target, and open base collar. -/
def UniformNormalGeometry.restrictRadius (d : UniformNormalGeometry g a b)
    (r : ℝ) (hr : 0 < r) (hrd : r ≤ d.radius) : UniformNormalGeometry g a b := by
  let L := d.graph.source ∩ (fun q : ℝ × TangentBundle I M =>
    Real.sqrt ((g q.1).inner q.2.proj q.2.snd q.2.snd)) ⁻¹' Iio (4 * r)
  have hL : IsOpen L := d.norm_continuousOn.isOpen_inter_preimage
    d.graph.open_source isOpen_Iio
  let Φ := DifferentialGeometry.Topology.PartialDiffeomorph.restrict d.graph L hL
  have hsrc : Φ.source = {q | (q.1, q.2.proj) ∈ d.base ∧
      q.2.snd ∈ gBall (g q.1) q.2.proj (4 * r)} := by
    change d.graph.source ∩ L = _
    rw [inter_eq_right.mpr inter_subset_left]
    ext q
    change (q ∈ d.graph.source ∧ Real.sqrt ((g q.1).inner q.2.proj q.2.snd q.2.snd) <
      4 * r) ↔ _
    rw [d.source_eq]
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · intro h
      exact ⟨⟨h.1, h.2.trans_le (mul_le_mul_of_nonneg_left hrd (by norm_num))⟩, h.2⟩
  have htgt : Φ.target = {q | (q.1, q.2.1) ∈ d.base ∧
      q.2.2 ∈ riemannianBallOf (g q.1) q.2.1 (4 * r)} := by
    rw [← Φ.toPartialEquiv.image_source_eq_target]
    ext q
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hzold : z ∈ d.graph.source := hz.1
      have hznew := hz
      rw [hsrc] at hznew
      change ((d.graph.toFun z).1, (d.graph.toFun z).2.1) ∈ d.base ∧
        (d.graph.toFun z).2.2 ∈ riemannianBallOf (g (d.graph.toFun z).1)
          (d.graph.toFun z).2.1 (4 * r)
      rw [d.graph_eq]
      refine ⟨hznew.1, ?_⟩
      change riemannianEDistOf (g z.1) z.2.proj (expMap (g z.1) z.2.proj z.2.snd) < _
      rw [d.radial_distance z hzold]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 4 * r)).mpr hznew.2
    · intro hq
      have hold : q ∈ d.graph.target := by
        rw [d.target_eq]
        exact ⟨hq.1, hq.2.trans_le (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left hrd (by norm_num)))⟩
      have hinv : d.graph.invFun q ∈ d.graph.source := d.graph.map_target hold
      have he : d.graph.toFun (d.graph.invFun q) = q := d.graph.right_inv hold
      have hd := d.radial_distance (d.graph.invFun q) hinv
      have hdist : riemannianEDistOf (g q.1) q.2.1 q.2.2 =
          ENNReal.ofReal (Real.sqrt ((g (d.graph.invFun q).1).inner
            (d.graph.invFun q).2.proj (d.graph.invFun q).2.snd (d.graph.invFun q).2.snd)) := by
        conv_lhs => rw [← he, d.graph_eq]
        exact hd
      refine ⟨d.graph.invFun q, ⟨hinv, hinv, ?_⟩, he⟩
      change Real.sqrt _ < 4 * r
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 4 * r)).mp
        (hdist.symm ▸ hq.2)
  exact ⟨r, hr, d.base, d.base_open, d.slab_subset, Φ, hsrc, htgt, d.graph_eq,
    fun q hq => d.domain q hq.1, fun q hq => d.radial_distance q hq.1,
    d.distance_smooth.mono inter_subset_left⟩

/-- Restriction keeps exactly the selected scale. -/
theorem UniformNormalGeometry.restrictRadius_radius (d : UniformNormalGeometry g a b)
    (r : ℝ) (hr : 0 < r) (hrd : r ≤ d.radius) :
    (d.restrictRadius r hr hrd).radius = r := rfl

end RicciFlow.Geometry.Metric.Family
