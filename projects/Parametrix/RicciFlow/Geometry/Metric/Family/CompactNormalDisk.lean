/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.CompactDistanceComparison
import DifferentialGeometry.Geometry.Metric.CompactTangentBall
import RicciFlow.Geometry.Metric.Family.UniformNormalGeometry

/-! # Compact closed actual normal disks and their exact distance-tube images -/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped Topology ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
namespace RicciFlow.Geometry.Metric.Family
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
/-- Actual joint coefficient continuity gives continuity of the explicit
metric norm on the fixed time-tangent bundle, without changing its norm instances. -/
theorem continuousOn_family_tangent_norm
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ}
    (hg : ContinuousOn
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ)) :
    ContinuousOn (fun q : ℝ × TangentBundle I M =>
      Real.sqrt ((g q.1).inner q.2.proj q.2.snd q.2.snd)) (J ×ˢ univ) := by
  have hc : ContinuousOn
      (fun q : ℝ × TangentBundle I M =>
        (⟨q.2.proj, (g q.1).inner q.2.proj⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ) :=
    hg.comp (continuous_fst.prodMk ((FiberBundle.continuous_proj E (TangentSpace I)).comp
      continuous_snd)).continuousOn (fun _ h => ⟨h.1, mem_univ _⟩)
  have hq : ContinuousOn (fun q : ℝ × TangentBundle I M =>
      (g q.1).inner q.2.proj q.2.snd q.2.snd) (J ×ˢ univ) := by
    intro q hq
    have hp : ContinuousWithinAt
        (fun q : ℝ × TangentBundle I M => TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ)
          q.2.proj ((g q.1).inner q.2.proj q.2.snd q.2.snd)) (J ×ˢ univ) q :=
      (hc q hq).clm_bundle_apply₂ (F₁ := E) (F₂ := E)
        continuousWithinAt_snd continuousWithinAt_snd
    rw [FiberBundle.continuousWithinAt_totalSpace] at hp
    exact hp.2
  exact hq.sqrt

variable [T2Space M] [CompactSpace M]

/-- A closed actual metric disk over compact times and the compact manifold
is compact in the original fixed tangent-bundle topology. -/
theorem isCompact_family_tangent_disk
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {K : Set ℝ} (hK : IsCompact K) (hKJ : K ⊆ J) (R : ℝ) :
    IsCompact {q : ℝ × TangentBundle I M | q.1 ∈ K ∧
      Real.sqrt ((g q.1).inner q.2.proj q.2.snd q.2.snd) ≤ R} := by
  have hl : LocallySmoothOn g K := by
    intro p hp
    exact ⟨J ×ˢ univ, (hJ.prod isOpen_univ).mem_nhds ⟨hKJ hp.1, hp.2⟩,
      fun q => (g q.1).inner q.2, hg, fun _ _ _ => rfl⟩
  have hn := continuousOn_family_tangent_norm g
    (hg.continuousOn.mono (prod_mono hKJ Subset.rfl))
  have hs : IsClosed {q : ℝ × TangentBundle I M | q.1 ∈ K ∧
      Real.sqrt ((g q.1).inner q.2.proj q.2.snd q.2.snd) ≤ R} := by
    simpa only [mem_prod, mem_univ, and_true] using
      (hK.isClosed.prod isClosed_univ).isClosed_le hn continuousOn_const
  obtain ⟨c, hc, hlow⟩ := metric_lower_on_compact_time g hK isCompact_univ (g 0)
    hl.continuous_metricTimeBundleQuad
  have hcpt := hK.prod (isCompact_metric_tangent_closedBall (g 0) (Real.sqrt c⁻¹ * R))
  apply hcpt.of_isClosed_subset hs
  intro q hq
  refine ⟨hq.1, ?_⟩
  have hh := mul_le_mul_of_nonneg_left
    (hlow q.1 hq.1 q.2.proj (mem_univ _) q.2.snd) (inv_nonneg.mpr hc.le)
  have hqq : (g 0).inner q.2.proj q.2.snd q.2.snd ≤
      c⁻¹ * (g q.1).inner q.2.proj q.2.snd q.2.snd := by
    simpa only [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] using hh
  have hroot := Real.sqrt_le_sqrt hqq
  rw [Real.sqrt_mul (inv_nonneg.mpr hc.le)] at hroot
  exact hroot.trans (mul_le_mul_of_nonneg_left hq.2 (Real.sqrt_nonneg _))

variable {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ}

/-- The exact smaller closed distance tube, with both time endpoints retained. -/
def UniformNormalGeometry.closedTube (_d : UniformNormalGeometry g a b) (R : ℝ) :
    Set (ℝ × (M × M)) :=
  {q | q.1 ∈ Icc a b ∧ riemannianEDistOf (g q.1) q.2.1 q.2.2 ≤ ENNReal.ofReal R}

omit [T2Space M] [CompactSpace M] in
/-- The actual exponential identifies the closed metric tangent disk with
the exact smaller closed distance tube; no off-diagonal points are discarded. -/
theorem UniformNormalGeometry.image_closed_disk (d : UniformNormalGeometry g a b)
    {R : ℝ} (hR : 0 ≤ R) (hRr : R < 4 * d.radius) :
    d.graph '' {q : ℝ × TangentBundle I M | q.1 ∈ Icc a b ∧
      Real.sqrt ((g q.1).inner q.2.proj q.2.snd q.2.snd) ≤ R} = d.closedTube R := by
  have hsrc {q : ℝ × TangentBundle I M}
      (hq : q.1 ∈ Icc a b ∧ Real.sqrt ((g q.1).inner q.2.proj q.2.snd q.2.snd) ≤ R) :
      q ∈ d.graph.source := by
    rw [d.source_eq]
    exact ⟨d.slab_subset ⟨hq.1, mem_univ _⟩, hq.2.trans_lt hRr⟩
  ext q
  constructor
  · rintro ⟨z, hz, rfl⟩
    change (d.graph.toFun z).1 ∈ Icc a b ∧
      riemannianEDistOf (g (d.graph.toFun z).1) (d.graph.toFun z).2.1
        (d.graph.toFun z).2.2 ≤ ENNReal.ofReal R
    rw [d.graph_eq]
    exact ⟨hz.1, (d.radial_distance z (hsrc hz)).le.trans (ENNReal.ofReal_le_ofReal hz.2)⟩
  · intro hq
    have htarget : q ∈ d.graph.target := by
      rw [d.target_eq]
      exact ⟨d.slab_subset ⟨hq.1, mem_univ _⟩,
        hq.2.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hR).mpr hRr)⟩
    obtain ⟨ht, hy, hx⟩ := d.inverse_coordinates htarget
    refine ⟨d.graph.invFun q, ⟨ht ▸ hq.1, ?_⟩, d.graph.right_inv htarget⟩
    have hd := d.radial_distance (d.graph.invFun q) (d.graph.map_target htarget)
    have he : d.graph.toFun (d.graph.invFun q) = q := d.graph.right_inv htarget
    have hdist : riemannianEDistOf (g q.1) q.2.1 q.2.2 =
        ENNReal.ofReal (Real.sqrt ((g (d.graph.invFun q).1).inner
          (d.graph.invFun q).2.proj (d.graph.invFun q).2.snd (d.graph.invFun q).2.snd)) := by
      conv_lhs => rw [← he, d.graph_eq]
      exact hd
    exact (ENNReal.ofReal_le_ofReal_iff hR).mp (hdist.symm ▸ hq.2)

omit [T2Space M] [CompactSpace M] in
/-- Every smaller closed tube is contained in the original open normal target. -/
theorem UniformNormalGeometry.closedTube_subset (d : UniformNormalGeometry g a b)
    {R : ℝ} (hR : 0 ≤ R) (hRr : R < 4 * d.radius) : d.closedTube R ⊆ d.graph.target := by
  intro q hq
  rw [d.target_eq]
  exact ⟨d.slab_subset ⟨hq.1, mem_univ _⟩,
    hq.2.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hR).mpr hRr)⟩

/-- Compactness of the full closed distance tube follows from its actual
closed tangent-disk parametrization, including on disconnected manifolds. -/
theorem UniformNormalGeometry.isCompact_closedTube (d : UniformNormalGeometry g a b)
    {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    (hJab : Icc a b ⊆ J) {R : ℝ} (hR : 0 ≤ R) (hRr : R < 4 * d.radius) :
    IsCompact (d.closedTube R) := by
  rw [← d.image_closed_disk hR hRr]
  apply (isCompact_family_tangent_disk g hJ hg isCompact_Icc hJab R).image_of_continuousOn
  apply d.graph.contMDiffOn_toFun.continuousOn.mono
  intro q hq
  rw [d.source_eq]
  exact ⟨d.slab_subset ⟨hq.1, mem_univ _⟩, hq.2.trans_lt hRr⟩

end RicciFlow.Geometry.Metric.Family
