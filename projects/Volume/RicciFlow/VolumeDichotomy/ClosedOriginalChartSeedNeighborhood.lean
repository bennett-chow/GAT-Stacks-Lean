/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientSignedLimit
import RicciFlow.VolumeDichotomy.ClosedOriginalAtlasSignedSlice
import RicciFlow.VolumeDichotomy.ClosedLineCompactHeatSeed

/-! # Comparing two limiting regular charts through the native slice manifold -/

noncomputable section
open Set Filter Function TopologicalSpace DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- A compact test extended by zero from one regular chart is smooth on the
other. Every common point has a precompact open neighborhood whose closure
lies in their overlap, even if the ambient regular slice is incomplete. -/
theorem original_chart_seed_smooth_and_open_overlap (σ : ℕ → ℕ)
    (A B : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (t : ℝ) (ha : t ∈ interior A.lim.times) (hb : t ∈ interior B.lim.times)
    (pa : A.lim.Carrier) (pb : B.lim.Carrier) (f : B.lim.Carrier → ℝ)
    (sf : ContMDiff (𝓡 B.lim.dim) 𝓘(ℝ) ∞ f) (cf : HasCompactSupport f) :
    let a := A.lim.slice ⟨t, interior_subset ha⟩
    let b := B.lim.slice ⟨t, interior_subset hb⟩
    ContMDiff (𝓡 A.lim.dim) 𝓘(ℝ) ∞ (b.extend f 0 ∘ a) ∧
      ∀ p : A.lim.Carrier, a p ∈ range b →
        ∃ S : Set A.lim.Carrier, IsCompact S ∧ p ∈ interior S ∧
          ∀ z ∈ S, ∃ y : B.lim.Carrier, A.lim.toSpaceTime (z,⟨t,interior_subset ha⟩) =
            B.lim.toSpaceTime (y,⟨t,interior_subset hb⟩) := by
  classical
  intro a b
  let da := P.original_strict_past_chart_dimension σ A (interior_subset ha) pa
  let db := P.original_strict_past_chart_dimension σ B (interior_subset hb) pb
  have ta : t ∈ A.lim.openTimes := ⟨interior_subset ha,
    mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp ha)⟩
  have tb : t ∈ B.lim.openTimes := ⟨interior_subset hb,
    mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hb)⟩
  let va := A.lim.toSliceManifold ta da
  let vb := B.lim.toSliceManifold tb db
  let e := SliceManifold.toSlice (F := (P.originalOpenPairs none).flow)
    (n := Module.finrank ℝ E) (A.lim.times_subset ta.1)
  have eq (x : A.lim.Carrier) (y : B.lim.Carrier) : va x = vb y ↔ a x = b y :=
    (show Injective e from SliceManifold.injective_toSlice (A.lim.times_subset ta.1)).eq_iff.symm
  have binj : Injective vb := B.lim.injective_toSliceManifold _ _
  have hB := B.lim.isLocalDiffeomorph_toSliceManifold tb db
  have hA := A.lim.isLocalDiffeomorph_toSliceManifold ta da
  have fn : b.extend f 0 ∘ a = vb.extend f 0 ∘ va := by
    funext x
    by_cases hit : va x ∈ range vb
    · obtain ⟨y,hy⟩ := hit
      change b.extend f 0 (a x) = vb.extend f 0 (va x)
      have bi : Injective b := B.lim.injective_slice _
      rw [(eq x y).mp hy.symm,← hy,bi.extend_apply,binj.extend_apply]
    · have no : a x ∉ range b := fun ⟨y,hy⟩ => hit ⟨y,((eq x y).mpr hy.symm).symm⟩
      simp only [Function.comp_apply,extend_apply' _ _ _ hit,extend_apply' _ _ _ no,Pi.zero_apply]
  constructor
  · rw [fn]
    exact (closedLine_compact_chart_seed_smooth vb hB binj sf cf).comp hA.contMDiff
  intro p hit
  obtain ⟨q,hq⟩ := hit
  let W := va ⁻¹' range vb
  have op : IsOpen W := (B.lim.isOpen_range_toSliceManifold tb db).preimage hA.contMDiff.continuous
  have yes : p ∈ W := ⟨q,((eq p q).mpr hq.symm).symm⟩
  let : LocallyCompactSpace A.lim.Carrier :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin A.lim.dim)) _
  obtain ⟨S,compact,near,inside⟩ := exists_compact_between (isCompact_singleton (x := p))
    op (singleton_subset_iff.mpr yes)
  refine ⟨S,compact,singleton_subset_iff.mp near,?_⟩
  intro z hz
  obtain ⟨y,hy⟩ := inside hz
  refine ⟨y,?_⟩
  simpa only [RegularChart.toSpaceTime, SpaceTime.mk.injEq, heq_eq_eq, true_and]
    using (eq z y).mp hy.symm

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
