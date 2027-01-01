/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalAtlasSliceRange
import RicciFlow.VolumeDichotomy.ClosedOriginalAllPoleAtlasMass

/-! # Density of the full-mass comparison atlas in the native regular slice -/
noncomputable section
open Set Function Filter MeasureTheory TopologicalSpace DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- Full distinguished mass at this slice makes the given chart domain dense in its
native manifold. The chart family and all of its comparison maps are kept. -/
theorem dense_original_atlas_slice_of_unit_mass
    (hdim : Module.finrank ℝ E = 4) (σ : ℕ → ℕ) {ι : Type*}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (τ : (P.originalOpenPairs none).times) :
    let s : Q.times := ⟨τ,τ.2.2⟩
    let μ := (Q.conjugate.probability s : Measure (Q.flow.Slice s))
    μ (⋃ j : {i // τ.val ∈ interior (K i).lim.times},
      range ((K j.val).lim.slice ⟨τ, interior_subset j.property⟩)) = 1 →
      Dense (P.originalAtlasSliceDomain σ K τ 4).carrier := by
  intro s μ full
  let F := (P.originalOpenPairs none).flow
  let V := P.originalAtlasSliceDomain σ K τ 4
  let f := SliceManifold.toSlice (F := F) (n := 4) τ.2
  let e (x : V) := f x.val
  have emb := SliceManifold.isOpenEmbedding_toSlice_of_ne_zero (F := F) τ.2 (by decide : 4 ≠ 0)
  have op : IsOpen (range e) := (emb.comp V.isOpenEmbedding').isOpen_range
  let : IsProbabilityMeasure μ := (Q.conjugate.probability s).property
  let : μ.IsOpenPosMeasure := (Measure.isOpenPosMeasure_iff_support_eq_univ _).mpr (Q.fullSupport s)
  have mass : μ (range e) = 1 := (congrArg μ (P.original_atlas_slice_range σ K τ hdim)).trans full
  have dense := μ.dense_of_ae ((mem_ae_iff_prob_eq_one (μ := μ) op.measurableSet).mpr mass)
  have same : f ⁻¹' range e = V.carrier := by
    ext x
    constructor
    · rintro ⟨y,hy⟩
      exact (emb.injective hy) ▸ y.property
    · exact fun hx => ⟨⟨x,hx⟩,rfl⟩
  exact same ▸ dense.preimage emb.isOpenMap

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
