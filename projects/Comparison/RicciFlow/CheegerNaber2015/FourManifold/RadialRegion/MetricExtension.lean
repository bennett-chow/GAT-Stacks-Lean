import RicciFlow.CheegerNaber2015.FourManifold.QuotientCone.LocalPullback
import DifferentialGeometry.Geometry.Metric.Construction.LocalExtension
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.OpenCodRestrict

/-! Extending a smooth open Euclidean metric while preserving its local two-point distances. -/
noncomputable section
open Set Manifold Filter TopologicalSpace
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A metric on an open parameter domain agrees near a specified point with a metric defined
on all of Euclidean space, both on tangent inner products and on original intrinsic distances
of every pair of points in the smaller neighborhood. -/
theorem exists_model_metric_extension_with_distance (U : Opens E)
    (q : SmoothRiemannianMetric 𝓘(ℝ, E) U) (x : U) :
    ∃ (g : SmoothRiemannianMetric 𝓘(ℝ, E) E) (W : Opens E) (hWU : W ≤ U), (x : E) ∈ W ∧
      (∀ z : W, ∀ v w : E, g.inner (z : E) v w = q.inner (Opens.inclusion hWU z) v w) ∧
      ∀ z w : W, riemannianEDistOf g z.val w.val =
        riemannianEDistOf q (Opens.inclusion hWU z) (Opens.inclusion hWU w) := by
  obtain ⟨g,V,hVU,hxV,hagree⟩ := exists_model_metric_extension U q x
  let j : V → U := Opens.inclusion hVU
  have hj : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ j := fun y =>
    isLocalDiffeomorphAt_subtypeCodRestrict (f := (Subtype.val : V → E))
      (fun z => hVU z.property) (isLocalDiffeomorph_subtype_val V y)
  let x' : V := ⟨x,hxV⟩
  obtain ⟨S,hS,hSd⟩ := exists_local_distance_of_isometric_differential
    (g.restrictOpen V) q j hj (fun z v w => by
      change q.inner (j z) (mfderiv _ _ (Opens.inclusion hVU) z v)
        (mfderiv _ _ (Opens.inclusion hVU) z w) = g.inner z.val v w
      rw [mfderiv_opens_incl]
      exact (hagree z v w).symm) x'
  obtain ⟨T,hT,hTd⟩ := Geometry.Metric.exists_mem_nhds_riemannianEDistOf_restrictOpen_eq g V x'
  have hs : Subtype.val '' S ∈ 𝓝 (x : E) :=
    (V.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq x') ▸
      mem_map.mpr (mem_of_superset hS (subset_preimage_image _ _))
  obtain ⟨W,hW,hoW,hxW⟩ := mem_nhds_iff.mp (inter_mem hs hT)
  have hWV (z : W) : (z : E) ∈ V := by
    obtain ⟨u,_,hu⟩ := (hW z.property).1
    exact hu ▸ u.property
  let O : Opens E := ⟨W,hoW⟩
  have sub : O ≤ U := fun z hz => hVU (hWV ⟨z,hz⟩)
  refine ⟨g,O,sub,hxW,fun z v w => hagree ⟨z,hWV z⟩ v w,?_⟩
  intro z w
  obtain ⟨a,ha,he⟩ := (hW z.property).1
  obtain ⟨b,hb,hf⟩ := (hW w.property).1
  have ht := hTd a b (he ▸ (hW z.property).2) (hf ▸ (hW w.property).2)
  have hh := ht.symm.trans (hSd a ha b hb)
  convert hh using 2
  all_goals
    first
    | exact he.symm
    | exact hf.symm
    | exact Subtype.ext he.symm
    | exact Subtype.ext hf.symm

end DifferentialGeometry.FourManifold
