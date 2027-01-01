/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalAtlasSignedSlice
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientSignedLimit
import RicciFlow.Bamler.MetricFlow.SliceMetric

/-! # The prescribed whole chart as a local isometry into its native slice -/

noncomputable section
open Set Function Filter TopologicalSpace DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- The actual slice chart lifts to an injective local isometry into the
selected atlas, for the restriction of the native limit metric. -/
theorem original_whole_chart_in_native_slice (σ : ℕ → ℕ) {ι : Type*}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (t : (P.originalOpenPairs none).times) (j : ι) (ht : t.val ∈ interior (K j).lim.times)
    (p : (K j).lim.Carrier) :
    let n := Module.finrank ℝ E
    let F := (P.originalOpenPairs none).flow
    let V := P.originalAtlasSliceDomain σ K t n
    let G := (SliceManifold.metric F t n).restrictOpen V
    let e (x : V) := SliceManifold.toSlice (F := F) t.2 x.val
    ∃ (a : (K j).lim.Carrier → V) (ha : IsLocalDiffeomorph (𝓡 (K j).lim.dim) (𝓡 n) ∞ a),
      Injective a ∧ localPullMetric G a ha = (K j).lim.metric t ∧
        ∀ x, e (a x) = (K j).lim.slice ⟨t, interior_subset ht⟩ x := by
  intro n F V G e
  have dim := P.original_strict_past_chart_dimension σ (K j) (interior_subset ht) p
  have tm : t.val ∈ (K j).lim.openTimes := ⟨interior_subset ht,
    mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp ht)⟩
  let m := (K j).lim.toSliceManifold tm dim
  let a (x : (K j).lim.Carrier) : V := ⟨m x,mem_iUnion.mpr ⟨j,
    mem_iUnion.mpr ⟨ht,mem_iUnion.mpr ⟨dim,x,rfl⟩⟩⟩⟩
  let hm := (K j).lim.isLocalDiffeomorph_toSliceManifold tm dim
  let hv := isLocalDiffeomorph_subtype_val (I := 𝓡 n) V
  have ha : IsLocalDiffeomorph (𝓡 (K j).lim.dim) (𝓡 n) ∞ a := by
    intro x
    have ca : Continuous a := hm.contMDiff.continuous.subtype_mk _
    exact isLocalDiffeomorphAt_of_comp_right ca.continuousAt (hv (a x)) (hm x)
  refine ⟨a,ha,fun x y eq => (K j).lim.injective_toSliceManifold tm dim (congrArg Subtype.val eq),
    ?_,fun _ => rfl⟩
  change localPullMetric ((SliceManifold.metric F t n).restrictOpen V) a ha = _
  rw [← localPullMetric_subtype_val,localPullMetric_comp _ _ _ hv ha hm]
  exact (K j).lim.localPullMetric_sliceMetric tm dim

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation

namespace RicciFlow.VolumeDichotomy

/-- Injecting both chart observations into a larger ambient set preserves
their zero extensions, even at points outside the chart image. -/
theorem closedChart_extend_through_injective_slice {A V X : Type*}
    (a : A → V) (e : V → X) (b : A → X) (h : ∀ z, e (a z) = b z)
    (ia : Injective a) (ie : Injective e) (f : A → ℝ) (y : V) :
    a.extend f 0 y = b.extend f 0 (e y) := by
  have ib : Injective b := fun z v same => ia (ie ((h z).trans (same.trans (h v).symm)))
  by_cases inside : y ∈ range a
  · obtain ⟨z,rfl⟩ := inside
    rw [h,ia.extend_apply,ib.extend_apply]
  · have out : e y ∉ range b := fun ⟨z,hz⟩ => inside ⟨z,ie ((h z).trans hz)⟩
    simp only [extend_apply' _ (0 : V → ℝ) _ inside,extend_apply' _ (0 : X → ℝ) _ out,
      Pi.zero_apply]

end RicciFlow.VolumeDichotomy
