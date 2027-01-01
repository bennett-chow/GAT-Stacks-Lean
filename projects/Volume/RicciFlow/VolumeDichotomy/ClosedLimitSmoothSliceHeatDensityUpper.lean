/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLimitChartHeatDensityUpper
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientAtlas

/-! # A uniform physical kernel cap on compact smooth pole families

Bamler III v2, `Lem_limit_HK_bound(a)` and `eq_general_fs_bounds`.
The compact family and all earlier points belong to the actual original
smooth-convergence locus. No equality of that locus with the full intrinsic
regular part, integrability, tail control or shell estimate is asserted.
-/
noncomputable section
open Set Filter DifferentialGeometry Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.MetricFlow.SmoothConvergence RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- For every compact set of smooth poles in one fixed strict-past slice,
one cap bounds the physical regular kernel at every smooth earlier point
and every separated backward scale. A compact set may meet many charts. -/
theorem original_compact_smooth_slice_heat_density_upper
    (full : Q.times = Iic h)
    (hH : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (hpole : Q.HasSingletonSlice h) (hdim : Module.finrank ℝ E = 4)
    (hI : ∀ o, (P.originalOpenPairs o).times.OrdConnected)
    (hIn : ∀ o, (P.originalOpenPairs o).times.Nontrivial)
    (hc : RegularPartsCompatible P.originalOpenPairs) :
    let R := P.originalOpenPairs none
    let S := smoothSet P.originalOpenComparison ∅ hI hIn hc
    ∀ (s : R.times) (B : Set (R.flow.Slice s)), IsCompact B →
      (∀ x ∈ B, (⟨s, x⟩ : R.flow.SpaceTime) ∈ S) →
      ∀ {α : ℝ}, 0 < α → ∀ β : ℝ≥0, ∃ M : ℝ, 0 < M ∧
        ∀ x ∈ B, ∀ ρ ∈ Icc α (β : ℝ), ∀ w ∈ S, (w.time : ℝ) = s - ρ ^ 2 →
          R.flow.regularPartHeatKernel ⟨s, x⟩ w ≤ M := by
  classical
  intro R S s B hB regular α hα β
  obtain ⟨_, _, _, σ, hσ, ι, _, K, cover, _, _, _⟩ :=
    P.exists_common_atlas_on_original_strict_past full hH
  have hacc : IsLeftAccumulationTime R.times s := isLeftAccumulationTime_of_Ioo_subset
    (a := (s : ℝ) - 1) (by linarith) (fun q hq => (P.originalOpenPairs_times full none).ge
      (hq.2.trans s.2.1))
  let bounded (M : ℝ) (x : R.flow.Slice s) := ∀ ρ ∈ Icc α (β : ℝ),
    ∀ w ∈ S, (w.time : ℝ) = s - ρ ^ 2 → R.flow.regularPartHeatKernel ⟨s, x⟩ w ≤ M
  have localBound (x : B) : ∃ (U : Set (R.flow.Slice s)) (M : ℝ),
      U ∈ 𝓝 x.val ∧ 0 < M ∧ ∀ z ∈ U, bounded M z := by
    obtain ⟨i, p, ht, eq⟩ := cover _ (regular x.val x.property)
    let φ := (K i).lim
    have tφ : (s : ℝ) ∈ φ.times := interior_subset ht
    let st : φ.times := ⟨s, tφ⟩
    have px : φ.slice st p = x.val := eq_of_heq (SpaceTime.mk.inj eq).2
    let : LocallyCompactSpace φ.Carrier :=
      ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin φ.dim)) φ.Carrier
    obtain ⟨C, hC, hp⟩ := exists_compact_mem_nhds p
    obtain ⟨M, hM, bound⟩ := P.original_chart_compact_poles_heat_density_upper full hH hpole
      hdim σ hσ (K i) st C hC hα β
    refine ⟨φ.slice st '' interior C, M, ?_, hM, ?_⟩
    · rw [← px]
      exact (φ.isOpenMap_slice tφ hacc _ isOpen_interior).mem_nhds
        (mem_image_of_mem _ (mem_interior_iff_mem_nhds.mpr hp))
    · rintro _ ⟨z, hz, rfl⟩ ρ hρ w hw time
      obtain ⟨j, y, hy, ey⟩ := cover w hw
      have member : (s : ℝ) - ρ ^ 2 ∈ interior (K j).lim.times := time ▸ hy
      have cap := bound (K j) z (interior_subset hz) ρ hρ member y
      have ee := congrArg (fun t : (K j).lim.times => (K j).lim.toSpaceTime (y, t))
        (Subtype.ext time.symm : (⟨(s : ℝ) - ρ ^ 2, interior_subset member⟩ : (K j).lim.times) =
          ⟨(w.time : ℝ), interior_subset hy⟩)
      rwa [ee, ey] at cap
  choose U c hU hcpos hcBound using localBound
  obtain ⟨T, covers⟩ := hB.elim_nhds_subcover' (fun x hx => U ⟨x, hx⟩)
    (fun x hx => hU ⟨x, hx⟩)
  have hn := Finset.sum_nonneg (s := T) (fun q _ => (hcpos q).le)
  refine ⟨(∑ q ∈ T, c q) + 1, by linarith, ?_⟩
  intro x hx ρ hρ w hw ht
  obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.mp (covers hx)
  have hle := Finset.single_le_sum (f := c) (fun q _ => (hcpos q).le) hq
  exact (hcBound q x hxq ρ hρ w hw ht).trans (by linarith)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
