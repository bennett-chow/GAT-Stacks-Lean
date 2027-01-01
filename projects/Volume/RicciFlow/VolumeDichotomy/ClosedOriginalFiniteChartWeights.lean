/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularSliceFiniteChartWeights
import RicciFlow.VolumeDichotomy.ClosedOriginalAtlasSliceDomain

/-! # Compactly supported weights in the prescribed original charts

The weights live on the same regular slice as the compact seed. Each full
support has a compact inverse image in its chosen chart, so the physical
transition estimates can be applied on a fixed compact core.
-/
noncomputable section
open Set Function TopologicalSpace DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- For each compact set in the original regular atlas, finitely many smooth
weights sum to one on a neighborhood and have compact supports represented
exactly by compact cores in their assigned charts. -/
theorem original_finite_compact_chart_weights (σ : ℕ → ℕ) {ι : Type*}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) (t : ℝ) (n : ℕ) :
    let F := (P.originalOpenPairs none).flow
    let V := P.originalAtlasSliceDomain σ K t n
    ∀ [SigmaCompactSpace V] (C : Set V), IsCompact C →
      ∃ (U : Opens V) (J : Type u) (_ : Finite J) (idx : J → ι)
        (ht : ∀ j, t ∈ interior (K (idx j)).lim.times) (dim : ∀ j, (K (idx j)).lim.dim = n)
        (w : J → V → ℝ), C ⊆ U ∧ (∀ x ∈ U, ∑ᶠ j, w j x = 1) ∧ ∀ j,
          Nonempty (K (idx j)).lim.Carrier ∧ ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (w j) ∧
          HasCompactSupport (w j) ∧
          (∀ x, w j x ∈ Icc 0 1) ∧
          ∃ A : Set (K (idx j)).lim.Carrier, IsCompact A ∧
            let time : t ∈ (K (idx j)).lim.openTimes := ⟨interior_subset (ht j),
              mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (ht j))⟩
            (K (idx j)).lim.toSliceManifold time (dim j) '' A =
              (Subtype.val : V → SliceManifold F t n) '' tsupport (w j) := by
  intro F V _ C hC
  let Z := {i : ι // t ∈ interior (K i).lim.times ∧
    (K i).lim.dim = n ∧ Nonempty (K i).lim.Carrier}
  let tm (a : Z) : t ∈ (K a.val).lim.openTimes := ⟨interior_subset a.property.1,
    mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp a.property.1)⟩
  let m (a : Z) := (K a.val).lim.toSliceManifold (tm a) a.property.2.1
  let W (a : Z) : Opens V := ⟨Subtype.val ⁻¹' range (m a),
    ((K a.val).lim.isOpen_range_toSliceManifold (tm a) a.property.2.1).preimage
      continuous_subtype_val⟩
  have covers (x : V) (_ : x ∈ C) : ∃ a : Z, x ∈ W a := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp x.property
    obtain ⟨ht,hi⟩ := mem_iUnion.mp hi
    obtain ⟨dim,y,eqn⟩ := mem_iUnion.mp hi
    exact ⟨⟨i,ht,dim,⟨y⟩⟩,y,eqn⟩
  obtain ⟨U,J,hJ,pick,w,sub,weights,total⟩ :=
    closedRegularSlice_finite_chart_weights (d := n) W C hC covers
  refine ⟨U,J,hJ,fun j => (pick j).val,fun j => (pick j).property.1,fun j => (pick j).property.2.1,
    w,sub,total,?_⟩
  intro j
  obtain ⟨sm,compact,inside,unit⟩ := weights j
  let L := (Subtype.val : V → _) '' tsupport (w j)
  have inRange : L ⊆ range (m (pick j)) := by
    rintro _ ⟨x,hx,rfl⟩
    exact inside hx
  have back : m (pick j) '' (m (pick j) ⁻¹' L) = L := image_preimage_eq_of_subset inRange
  have emb := ((K (pick j).val).lim.isOpenEmbedding_toSliceManifold (tm (pick j))
    (pick j).property.2.1).isEmbedding
  refine ⟨(pick j).property.2.2,sm,compact,unit,_,emb.isCompact_iff.mpr ?_,back⟩
  rw [back]
  exact compact.image continuous_subtype_val

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
