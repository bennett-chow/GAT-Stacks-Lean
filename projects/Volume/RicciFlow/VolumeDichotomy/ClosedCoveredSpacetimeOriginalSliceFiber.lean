/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalAtlasSliceDomain
import RicciFlow.VolumeDichotomy.ClosedCoveredRegularSpacetimeCoverage

/-! # The selected native slice is the closed physical-time fiber of the covered spacetime -/
noncomputable section
open Set Filter Topology TopologicalSpace RicciFlow.Geometry DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)


/-- The prescribed atlas slice embeds as exactly one closed clock level of its covered
regular spacetime. This same embedding can carry the distinguished slice measure and
compares the maximal spacetime characteristic with its physical slice endpoints. -/
theorem original_atlas_slice_is_closed_clock_fiber
    (σ : ℕ → ℕ) {ι : Type*} (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    {H : ℝ≥0} (conc : (P.originalOpenPairs none).flow.IsHConcentrated H) (t : ℝ) (n : ℕ) :
    let F := (P.originalOpenPairs none).flow
    let X := CoveredRegularSpacetime F (range fun i => (K i).lim) n
    let V := P.originalAtlasSliceDomain σ K t n
    ∃ e : V → X, IsClosedEmbedding e ∧
      (∀ x, CoveredRegularSpacetime.nativePoint (e x) = (x.val : F.regularPart)) ∧
      range e = {z | CoveredSpacetime.clock z = t} := by
  intro F X V
  have lift (x : V) : ∃ z : X, CoveredRegularSpacetime.nativePoint z = (x.val : F.regularPart) := by
    obtain ⟨i, member⟩ := mem_iUnion.mp x.property
    obtain ⟨ht, member⟩ := mem_iUnion.mp member
    obtain ⟨dim, a, eq⟩ := mem_iUnion.mp member
    let φ := (K i).lim
    let u : t ∈ φ.openTimes :=
      ⟨interior_subset ht, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp ht)⟩
    let p := φ.toRegularPartChart (a, ⟨t, u⟩)
    have tp : (p.val.time : ℝ) = t := rfl
    have it : (p.val.time : ℝ) ∈ interior (P.originalOpenPairs none).times :=
      tp ▸ interior_mono φ.times_subset ht
    refine ⟨⟨p, it, φ.toRegularPartChart, mem_image_of_mem _ (mem_range_self i), dim, _, rfl⟩, ?_⟩
    exact congrArg SliceManifold.val eq
  choose e eq using lift
  have conative : (CoveredRegularSpacetime.nativePoint : X → F.regularPart) ∘ e =
      SliceManifold.val ∘ (Subtype.val : V → SliceManifold F t n) := funext eq
  have embedding : IsEmbedding e := by
    apply (IsEmbedding.of_comp_iff
      CoveredRegularSpacetime.isOpenEmbedding_nativePoint.isEmbedding).mp
    rw [conative]
    exact SliceManifold.isEmbedding_val.comp V.isOpen.isOpenEmbedding_subtypeVal.isEmbedding
  have coordinates (z : X) :
      ∃ j, ∃ a : (K j).lim.Carrier, ∃ ht : CoveredSpacetime.clock z ∈ interior (K j).lim.times,
        ∃ hn : (K j).lim.dim = n,
          SliceManifold.val ((K j).lim.toSliceManifold ⟨interior_subset ht,
            mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp ht)⟩ hn a) =
              CoveredRegularSpacetime.nativePoint z := by
    obtain ⟨_, ⟨j, rfl⟩, hn, ⟨u, a⟩, rfl⟩ :=
      CoveredRegularSpacetime.exists_eq_toCoveredRegularSpacetime z
    exact ⟨j, a, interior_mono (fun _ h => h.1) u.property, hn, rfl⟩
  have hit : range e = {z | CoveredSpacetime.clock z = t} := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact (congrArg (fun w : F.regularPart => (w.val.time : ℝ)) (eq x)).trans x.val.time_val
    · intro ht
      obtain ⟨j, a, u, dim, same⟩ := coordinates z
      change CoveredSpacetime.clock z = t at ht
      have transfer (v : ℝ) (h : CoveredSpacetime.clock z = v) :
          ∃ x : P.originalAtlasSliceDomain σ K v n, (x.val : F.regularPart) =
            CoveredRegularSpacetime.nativePoint z := by
        subst v
        exact ⟨⟨_, mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨u, mem_iUnion.mpr ⟨dim, a, rfl⟩⟩⟩⟩, same⟩
      obtain ⟨x, hx⟩ := transfer t ht
      exact ⟨x, Subtype.ext ((eq x).trans hx)⟩
  refine ⟨e, ⟨embedding, ?_⟩, eq, hit⟩
  rw [hit]
  exact isClosed_eq (CoveredRegularSpacetime.contMDiff_clock conc).continuous continuous_const

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
