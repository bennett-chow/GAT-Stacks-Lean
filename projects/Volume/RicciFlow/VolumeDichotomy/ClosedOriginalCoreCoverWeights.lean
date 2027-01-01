/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalFiniteChartSeeds
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientSignedLimit

/-! # A second compact chart partition covering all physical seed cores -/

noncomputable section
open Set Function TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology BigOperators
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- On the selected regular slice, choose a finite smooth chart partition equal
to one on all the compact seed cores at once, including the full boundary of
each core. Both families are sampled from the given original atlas. -/
theorem original_chart_partition_on_finite_seed_cores (σ : ℕ → ℕ) {ι : Type*}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (τ : (P.originalOpenPairs none).times) {B : Type*} [Finite B] (idx : B → ι)
    (hb : ∀ k, τ.val ∈ interior (K (idx k)).lim.times)
    (qb : ∀ k, (K (idx k)).lim.Carrier)
    (C : ∀ k, Set (K (idx k)).lim.Carrier) (cC : ∀ k, IsCompact (C k)) :
    let n := Module.finrank ℝ E
    let V := P.originalAtlasSliceDomain σ K τ n
    ∀ [SigmaCompactSpace V], ∃ (J : Type u) (_ : Fintype J) (pick : J → ι)
      (ha : ∀ j, τ.val ∈ interior (K (pick j)).lim.times) (w : ∀ j, (K (pick j)).lim.Carrier → ℝ),
      (∀ j, Nonempty (K (pick j)).lim.Carrier ∧
        ContMDiff (𝓡 (K (pick j)).lim.dim) 𝓘(ℝ) ∞ (w j) ∧ HasCompactSupport (w j)) ∧
      ∀ k x, x ∈ C k → ∑ j, ((K (pick j)).lim.slice ⟨τ, interior_subset (ha j)⟩).extend
        (w j) 0 ((K (idx k)).lim.slice ⟨τ, interior_subset (hb k)⟩ x) = 1 := by
  classical
  intro n V _
  let F := (P.originalOpenPairs none).flow
  let e (x : V) := SliceManifold.toSlice (F := F) τ.2 x.val
  have inj : Injective e := (SliceManifold.injective_toSlice τ.2).comp Subtype.val_injective
  have dim k := P.original_strict_past_chart_dimension σ (K (idx k)) (interior_subset (hb k)) (qb k)
  have tm k : τ.val ∈ (K (idx k)).lim.openTimes := ⟨interior_subset (hb k),
    mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (hb k))⟩
  let m k (x : (K (idx k)).lim.Carrier) : V :=
    ⟨(K (idx k)).lim.toSliceManifold (tm k) (dim k) x,mem_iUnion.mpr ⟨idx k,
      mem_iUnion.mpr ⟨hb k,mem_iUnion.mpr ⟨dim k,x,rfl⟩⟩⟩⟩
  have cm k : Continuous (m k) :=
    ((K (idx k)).lim.continuous_toSliceManifold (tm k) (dim k)).subtype_mk _
  let T := ⋃ k, m k '' C k
  have ct : IsCompact T := isCompact_iUnion fun k => (cC k).image (cm k)
  let : LocallyCompactSpace V := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) V
  obtain ⟨D,cd,inner,_⟩ := exists_compact_between ct isOpen_univ (subset_univ T)
  obtain ⟨g,one,zero,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (𝓡 n) (n := ⊤) ct.isClosed inner
  have cg : HasCompactSupport (g : V → ℝ) := HasCompactSupport.intro cd zero
  obtain ⟨J,inst,pick,ha,w,valid,recover⟩ :=
    P.original_compact_seed_is_sum_of_prescribed_chart_seeds σ K τ n g g.contMDiff cg
  let _ := inst
  refine ⟨J,inst,pick,ha,w,valid,?_⟩
  intro k x hx
  have hit : m k x ∈ T := mem_iUnion.mpr ⟨k,x,hx,rfl⟩
  exact (recover (e (m k x))).trans ((inj.extend_apply g 0 _).trans (one.self_of_nhdsSet _ hit))

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
