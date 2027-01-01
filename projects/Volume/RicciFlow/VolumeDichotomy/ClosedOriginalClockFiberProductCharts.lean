/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCoveredSpacetimeOriginalSliceFiber
import RicciFlow.VolumeDichotomy.ClosedOriginalAtlasSignedSlice

/-! # Native product coordinates of the original physical time fiber -/
noncomputable section
open Set Function Filter Topology TopologicalSpace RicciFlow.Geometry DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- Around every native slice point the actual fiber inclusion in the covered spacetime
is the inclusion of a fixed-time slice of a prescribed product chart. -/
theorem original_clock_fiber_product_chart
    (σ : ℕ → ℕ) {ι : Type*} (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) (t : ℝ) (n : ℕ) :
    let F := (P.originalOpenPairs none).flow
    let A := range fun i => (K i).lim
    let V := P.originalAtlasSliceDomain σ K t n
    ∀ (e : V → CoveredRegularSpacetime F A n)
      (_ : ∀ x, CoveredRegularSpacetime.nativePoint (e x) = (x.val : F.regularPart)) (x : V),
      ∃ (i : ι) (hn : (K i).lim.dim = n) (u : (K i).lim.toRegularPartChart.interiorTimeDomain)
        (b : (K i).lim.Carrier → V) (a : (K i).lim.Carrier),
        (u : ℝ) = t ∧ IsLocalDiffeomorph (𝓡 (K i).lim.dim) (𝓡 n) ∞ b ∧ b a = x ∧
        ∀ y, e (b y) = (K i).lim.toCoveredRegularSpacetime (mem_range_self i) hn (u,y) := by
  intro F A V e native x
  obtain ⟨i, mem⟩ := mem_iUnion.mp x.property
  obtain ⟨ht, mem⟩ := mem_iUnion.mp mem
  obtain ⟨hn, a, eq⟩ := mem_iUnion.mp mem
  let φ := (K i).lim
  have openTime {s : ℝ} (hs : s ∈ interior φ.times) : s ∈ φ.openTimes :=
    ⟨interior_subset hs, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hs)⟩
  have inner : t ∈ interior φ.openTimes :=
    mem_interior_iff_mem_nhds.mpr
      (mem_of_superset (isOpen_interior.mem_nhds ht) (fun _ hs => openTime hs))
  let b (y : φ.Carrier) : V := ⟨φ.toSliceManifold (openTime ht) hn y,
    mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨ht, mem_iUnion.mpr ⟨hn,y,rfl⟩⟩⟩⟩
  have base := φ.isLocalDiffeomorph_toSliceManifold (openTime ht) hn
  have cont : Continuous b := base.contMDiff.continuous.subtype_mk _
  have chart : IsLocalDiffeomorph (𝓡 φ.dim) (𝓡 n) ∞ b := fun y =>
    isLocalDiffeomorphAt_of_comp_right cont.continuousAt
      (isLocalDiffeomorph_subtype_val (I := 𝓡 n) V (b y)) (base y)
  exact ⟨i,hn,⟨t,inner⟩,b,a,rfl,chart,Subtype.ext eq,fun y => Subtype.ext (native (b y))⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
