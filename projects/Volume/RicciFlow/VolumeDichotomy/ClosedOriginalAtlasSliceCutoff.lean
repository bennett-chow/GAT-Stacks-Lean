/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalAtlasSliceDomain
import RicciFlow.VolumeDichotomy.ClosedOriginalAtlasRadiusDistance
import RicciFlow.VolumeDichotomy.ClosedRegularChartRadiusNeighborhood
import RicciFlow.VolumeDichotomy.ClosedRegularSliceAtlasCutoff

/-! # Spatial cutoffs on the full slice covered by the prescribed physical atlas -/

noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry DifferentialGeometry.Geometry.Operator
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- A single spatially smooth cutoff on the entire atlas slice, with uniform
gradient cost and exact plateaus at the original physical radius thresholds.
The function measuring radius is common to all charts, times and scales. -/
theorem exists_original_smooth_cutoffs_on_ancient_atlas_slices
    (full : Q.times = Iic h)
    (hH : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (σ : ℕ → ℕ) (hσ : StrictMono σ) {ι : Type*}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) :
    ∃ R : (P.originalOpenPairs none).flow.SpaceTime → ℝ≥0∞,
      (∀ j (p : (K j).lim.Carrier) t, R ((K j).lim.toSpaceTime (p,t)) =
        P.originalAncientChartRadius σ (K j) t p) ∧ ∀ (t : ℝ) (n : ℕ) (r : ℝ), 0 < r →
        let V := P.originalAtlasSliceDomain σ K t n
        let g := (SliceManifold.metric (P.originalOpenPairs none).flow t n).restrictOpen V
        let rad (x : V) := R (x.val : (P.originalOpenPairs none).flow.regularPart)
        ∃ χ : V → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ) ∞ χ ∧ (∀ x, χ x ∈ Icc 0 1) ∧
          (∀ x, rad x ≤ ENNReal.ofReal r → χ x = 0) ∧
          (∀ x, ENNReal.ofReal (2*r) ≤ rad x → χ x = 1) ∧
          ∀ x, Real.sqrt (normGradSqFun g χ x) ≤
            (12 * Classical.choose Real.exists_pos_deriv_smoothCutoff_bound) / r := by
  obtain ⟨R, chart, localLaw⟩ :=
    P.exists_original_atlas_radius_with_patch_distance_bound full hH σ hσ K
  refine ⟨R, chart, ?_⟩
  intro t n r hr V g rad
  let F := (P.originalOpenPairs none).flow
  let G := SliceManifold.metric F t n
  let : SecondCountableTopology (SliceManifold F t n) := SliceManifold.secondCountableTopology
    ((P.original_strict_past_setting full hH).ordConnected_times none)
    (P.originalOpenPairs_nontrivial full none)
  let : LocallyCompactSpace V := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) V
  apply closedRegularSlice_exists_smooth_cutoff_of_local_radius_bounds g rad _ r hr
  intro x
  obtain ⟨j, hx⟩ := mem_iUnion.mp x.property
  obtain ⟨ht, hx⟩ := mem_iUnion.mp hx
  obtain ⟨hn, y, he⟩ := mem_iUnion.mp hx
  let φ := (K j).lim
  let W : Opens φ.Carrier := ⊤
  obtain ⟨_, c, dom, _, _, law⟩ := localLaw j t ht W ⟨y, by simp [W]⟩
  let p : c.domain := ⟨y, by rw [dom]; exact mem_univ y⟩
  let : LocallyCompactSpace c.domain :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin φ.dim)) _
  obtain ⟨U, hU, contains, compact⟩ := exists_isOpen_superset_and_isCompact_closure
    (isCompact_singleton (x := p))
  let U' : Opens c.domain := ⟨U, hU⟩
  let time : t ∈ φ.openTimes :=
    ⟨interior_subset ht, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp ht)⟩
  obtain ⟨A, near, unit⟩ := closedRegularChart_radius_bound_on_slice_neighborhood φ time hn R
    c.domain U' ⟨p, contains (mem_singleton p)⟩ (law U' compact)
  rw [show φ.toSliceManifold time hn p.val = x.val from he] at near
  have preimage : (Subtype.val : V → _) ⁻¹' A ∈ 𝓝 x :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds near
  obtain ⟨O, sub, op, hxO⟩ := mem_nhds_iff.mp preimage
  let O' : Opens V := ⟨O, op⟩
  refine ⟨O', hxO, ?_⟩
  intro a b
  exact (unit _ (sub a.property) _ (sub b.property)).trans (add_le_add_right
    ((riemannianEDistOf_le_restrictOpen G V a.val b.val).trans
      (riemannianEDistOf_le_restrictOpen g O' a b)) _)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
