/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientSignedLimit
import RicciFlow.VolumeDichotomy.ClosedOriginalFullMassAtlasEntropy
import RicciFlow.VolumeDichotomy.ClosedOriginalSmoothFromActualEntropy
import RicciFlow.Bamler.MetricFlow.RegularChartTimeRestriction

/-! # A single near-Euclidean entropy age detects regularity at the original pole

This proves the positive-age implication used in Bamler III, arXiv v2,
`Thm_Nash_on_tangent_cones`, on the given closed-source presentation.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry Bamler Bamler.MetricFlow Bamler.SmoothFlow
open scoped Manifold ContDiff Topology NNReal
universe u v
namespace RicciFlow.VolumeDichotomy

/-- Choose the threshold before the closed presentation, the original pole, or its age.
No regular chart at the tested point is required. The entire potential mean is computed
with the actual ambient transition kernel on one earlier slice. -/
theorem exists_closed_pole_regular_threshold_of_ambient_entropy
    (E : Type v) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NeZero (Module.finrank ℝ E)] (N : Type u) [TopologicalSpace N] [ChartedSpace E N]
    [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N] :
    ∃ ε > (0 : ℝ), ∀ {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
      (_ : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)
      (_ : Module.finrank ℝ E = 4) (_ : Q.times = Iic h) (_ : Q.HasSingletonSlice h)
      (_ : Q.flow.IsHConcentrated (bamlerHn 4)) (_ : BamlerUnitSplitStaticStatement E N)
      (_ : ClosedPastThreeSplitUnitRegularity E N)
      (z : Q.flow.SpaceTime) (_ : (z.time : ℝ) < h) (s : Q.times) (hs : s < z.time),
      -ε / 2 ≤ (∫ y, -Real.log (Q.flow.regularPartHeatKernel z ⟨s,y⟩) -
        2 * Real.log (4 * Real.pi * ((z.time : ℝ) - s)) ∂Q.flow.kernel s z.time hs.le z.point) - 2 →
      Q.flow.HasLocalDimension z 4 := by
  obtain ⟨ε,hε,criterion⟩ := exists_original_smooth_locus_threshold_of_actual_potential_mean E N
  refine ⟨ε,hε,?_⟩
  intro h L hh Q P dim full pole conc h17 hthree z hz s hs high
  have hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)) := dim.symm ▸ conc
  obtain ⟨σ,hσ,ι,_,K,_,cover,_,_,_,mass⟩ :=
    P.exists_original_stable_covering_atlas_of_full_mass dim full pole conc h17 hthree
  let F := (P.originalOpenPairs none).flow
  let t : (P.originalOpenPairs none).times := ⟨z.time,hz,z.time.2⟩
  let a : (P.originalOpenPairs none).times := ⟨s,(show (s : ℝ) < z.time from hs).trans hz,s.2⟩
  let p : F.SpaceTime := ⟨t,z.point⟩
  have idz : P.originalOpenPoint none p = z := by cases z; rfl
  have smooth : p ∈ P.originalSelectedSmoothLocus full hH σ := by
    apply criterion P full hH pole σ hσ K a p hs
    · exact (mass ⟨s,a.2.1⟩).2 z.time hs z.point
    · simp only [P.original_open_kernel_eq full,idz,dim,Nat.cast_ofNat]
      norm_num only
      exact high
  obtain ⟨j,w,hit,eq⟩ := cover p smooth
  have hd := P.original_strict_past_chart_dimension σ (K j) (interior_subset hit) w
  have native : F.HasLocalDimension p 4 := ⟨(K j).lim,hd.trans dim,
    mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hit),⟨w,_⟩,eq⟩
  have times := P.originalOpenPairs_times full none
  have op : IsOpen (P.originalOpenPairs none).times := times.symm ▸ isOpen_Iio
  have left (q : (P.originalOpenPairs none).times) :
      IsLeftAccumulationTime (P.originalOpenPairs none).times q :=
    isLeftAccumulationTime_of_Ioo_subset (a := (q : ℝ)-1) (by linarith)
      (fun y hy => times.ge (hy.2.trans (times.le q.2)))
  exact idz ▸ (hasLocalDimension_restrict_iff (F := Q.flow)
    (inter_subset_right : Iio h ∩ Q.times ⊆ Q.times)
    (ordConnected_Iio.inter (full.symm ▸ ordConnected_Iic))
    (op.preimage continuous_subtype_val) left p 4).mp native

end RicciFlow.VolumeDichotomy
