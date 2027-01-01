/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLimitSmoothSliceHeatDensityUpper
import RicciFlow.VolumeDichotomy.ClosedLimitHeatDensityRestriction
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientAtlas

/-! # The original physical limit kernel on a compact smooth pole family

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

/-- One cap for the actual unrestricted limit kernel. Later poles range over
one compact subset of a strict-past smooth slice. Earlier points range over
the entire original smooth-convergence locus at every allowed positive age.
The constant is chosen independently of all cutoff radii and earlier points. -/
theorem original_compact_smooth_slice_physical_heat_density_upper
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
          Q.flow.regularPartHeatKernel (P.originalOpenPoint none ⟨s, x⟩)
            (P.originalOpenPoint none w) ≤ M := by
  classical
  intro R S s B hB regular α hα β
  obtain ⟨M, hM, bound⟩ := P.original_compact_smooth_slice_heat_density_upper
    full hH hpole hdim hI hIn hc s B hB regular hα β
  refine ⟨M, hM, ?_⟩
  intro x hx ρ hρ w hw ht
  obtain ⟨_, _, _, σ, _, ι, _, K, cover, _, _, _⟩ :=
    P.exists_common_atlas_on_original_strict_past full hH
  obtain ⟨i, y, hy, ey⟩ := cover w hw
  have hO : (w.time : ℝ) ∈ (K i).lim.openTimes :=
    ⟨interior_subset hy, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hy)⟩
  have heq := P.original_strict_past_chart_kernel_eq_original full
    (⟨s, x⟩ : R.flow.SpaceTime) (K i).lim hO
    (show (w.time : ℝ) < s by rw [ht]; exact sub_lt_self _ (sq_pos_of_pos (hα.trans_le hρ.1))) y
  rw [ey] at heq
  rw [← heq]
  exact bound x hx ρ hρ w hw ht

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
