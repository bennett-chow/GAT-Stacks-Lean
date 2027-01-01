/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the ordinary topologies in regular charts.
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointback

/-! # Openness from full rank in the preferred charts

In equal finite dimensions the injective chart derivative is invertible.
Apply the inverse function theorem at each center and transport the
neighborhood filter through the two coordinate maps.
-/

open Filter Manifold
open scoped Manifold ContDiff Topology

namespace MMPCheck.Projective

variable {F Z V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace Z] [TopologicalSpace V] [ChartedSpace F Z] [ChartedSpace F V]
    [IsManifold 𝓘(ℂ, F) ∞ Z] [IsManifold 𝓘(ℂ, F) ∞ V]

local notation "IC" => 𝓘(ℂ, F)

/-- A holomorphic map with injective derivative in the preferred charts
of two manifolds modeled on the same complex vector space is open. -/
theorem chart_open (a : Z → V) (h : ContMDiff IC IC ∞ a)
    (hr : ∀ z : Z, Function.Injective
      (fderiv ℂ (chartAt F (a z) ∘ a ∘ (chartAt F z).symm) (chartAt F z z))) :
    IsOpenMap a := by
  let : CompleteSpace F := FiniteDimensional.complete ℂ F
  apply isOpenMap_iff_nhds_le.mpr
  intro z
  let p := chartAt F z
  let q := chartAt F (a z)
  have hp : z ∈ p.source := mem_chart_source _ _
  have hq : a z ∈ q.source := mem_chart_source _ _
  have hp' : p ∈ IsManifold.maximalAtlas IC ∞ Z := IsManifold.chart_mem_maximalAtlas z
  have hq' : q ∈ IsManifold.maximalAtlas IC ∞ V := IsManifold.chart_mem_maximalAtlas (a z)
  let A := q ∘ a ∘ p.symm
  have hc : ContMDiffAt IC IC ∞ (a ∘ p.symm) (p z) :=
    (h _).comp _ (contMDiffAt_symm_of_mem_maximalAtlas hp' (p.map_source hp))
  have hA : ContDiffAt ℂ ∞ A (p z) := by
    apply contMDiffAt_iff_contDiffAt.mp
    apply ContMDiffAt.comp _ _ hc
    rw [Function.comp_apply, p.left_inv hp]
    exact contMDiffAt_of_mem_maximalAtlas hq' hq
  let D := fderiv ℂ A (p z)
  let e := (D.toLinearMap.linearEquivOfInjective (hr z) rfl).toContinuousLinearEquiv
  have hd : HasFDerivAt A (e : F →L[ℂ] F) (p z) :=
    (hA.differentiableAt (by simp)).hasFDerivAt
  have hm : Filter.map (q ∘ a) (𝓝 z) = 𝓝 (q (a z)) := by
    have hz : A (p z) = q (a z) := by simp only [A, Function.comp_apply, p.left_inv hp]
    rw [← p.symm_map_nhds_eq hp, Filter.map_map, ← hz]
    exact (hA.hasStrictFDerivAt' hd (by simp)).map_nhds_eq_of_equiv
  have he : q.symm ∘ q ∘ a =ᶠ[𝓝 z] a := by
    filter_upwards [h.continuous.continuousAt.eventually (q.open_source.eventually_mem hq)]
      with y hy
    exact q.left_inv hy
  rw [← q.symm_map_nhds_eq hq, ← hm, Filter.map_map]
  exact (Filter.map_congr he).le

end MMPCheck.Projective
