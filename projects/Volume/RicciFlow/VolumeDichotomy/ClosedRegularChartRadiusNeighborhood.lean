/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.MetricFlow.SliceMetricDistance
import DifferentialGeometry.Geometry.Metric.RestrictionDistance

/-! # Transferring a two-point radius bound to the native regular slice -/

noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry DifferentialGeometry.Geometry.Metric
open Bamler Bamler.MetricFlow
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy

/-- If a radius obeys the unit bound for the intrinsic metric of a subpatch,
it obeys that bound for the native slice metric on a neighborhood of each
point in the subpatch. Only the two-point local isometry is needed. -/
theorem closedRegularChart_radius_bound_on_slice_neighborhood
    {I : Set ℝ} {F : MetricFlow.{u} I} (φ : F.RegularChart) {t : ℝ} {n : ℕ}
    (ht : t ∈ φ.openTimes) (hn : φ.dim = n) (R : F.SpaceTime → ℝ≥0∞)
    (W : Opens φ.Carrier) (U : Opens W) (p : U)
    (law : ∀ x y : U, R (φ.toSpaceTime (x.val.val, ⟨t, ht.1⟩)) ≤
      R (φ.toSpaceTime (y.val.val, ⟨t, ht.1⟩)) +
        riemannianEDistOf (((φ.metric t).restrictOpen W).restrictOpen U) x y) :
    ∃ V ∈ 𝓝 (φ.toSliceManifold ht hn p.val.val), ∀ x ∈ V, ∀ y ∈ V,
      R (x : F.regularPart) ≤ R (y : F.regularPart) +
        riemannianEDistOf (SliceManifold.metric F t n) x y := by
  let : LocallyCompactSpace φ.Carrier :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin φ.dim)) _
  let e (z : U) := φ.toSliceManifold ht hn z.val.val
  have he : Topology.IsOpenEmbedding e := ((φ.isOpenEmbedding_toSliceManifold ht hn).comp
    W.isOpen.isOpenEmbedding_subtypeVal).comp U.isOpen.isOpenEmbedding_subtypeVal
  obtain ⟨A, hA, dA⟩ := exists_mem_nhds_riemannianEDistOf_restrictOpen_eq
    ((φ.metric t).restrictOpen W) U p
  obtain ⟨B, hB, dB⟩ := exists_mem_nhds_riemannianEDistOf_restrictOpen_eq (φ.metric t) W p.val
  obtain ⟨C, hC, dC⟩ := φ.exists_mem_nhds_riemannianEDistOf_sliceMetric_eq ht hn p.val.val
  let good := {x : U | x.val ∈ A ∧ x.val.val ∈ B ∩ C}
  have near : good ∈ 𝓝 p := by
    have ha : (Subtype.val : U → W) ⁻¹' A ∈ 𝓝 p :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds hA
    have hb : (fun x : U => x.val.val) ⁻¹' (B ∩ C) ∈ 𝓝 p :=
      (continuous_subtype_val.comp continuous_subtype_val).continuousAt.preimage_mem_nhds
        (inter_mem hB hC)
    exact inter_mem ha hb
  refine ⟨e '' good, ?_, ?_⟩
  · change e '' good ∈ 𝓝 (e p)
    rw [← he.map_nhds_eq]
    exact image_mem_map near
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    change R (φ.toSpaceTime (x.val.val, ⟨t, ht.1⟩)) ≤
      R (φ.toSpaceTime (y.val.val, ⟨t, ht.1⟩)) +
        riemannianEDistOf (SliceManifold.metric F t n)
          (φ.toSliceManifold ht hn x.val.val) (φ.toSliceManifold ht hn y.val.val)
    rw [dC _ hx.2.2 _ hy.2.2, ← dB _ _ hx.2.1 hy.2.1, ← dA _ _ hx.1 hy.1]
    exact law x y

end RicciFlow.VolumeDichotomy
