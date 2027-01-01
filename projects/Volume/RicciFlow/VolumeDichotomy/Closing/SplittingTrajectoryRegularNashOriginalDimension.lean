/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashNativeDimension
import RicciFlow.VolumeDichotomy.ClosedOriginalAllPoleAtlasMass
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientSignedLimit

/-! # Ambient dimension of every actual native regular pole

The earlier overlap is selected using the same actual transition law and
the common original atlas. Neither dimension matching nor a full-mass
atlas is retained as an additional geometric premise.
-/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open Bamler.SmoothFlow DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy.Closing
universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}

/-- Every genuine regular chart in the strict-past original limit has the
original four-dimensional normalization. The split-static and three-split
regularity statements are used only through the proved common mass producer. -/
theorem original_native_regular_chart_dim_four
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic h) (hpole : Q.HasSingletonSlice h)
    (hH : Q.flow.IsHConcentrated (bamlerHn 4))
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    (φ : (P.originalOpenPairs none).flow.RegularChart) (p : φ.Carrier)
    (t : (P.originalOpenPairs none).times) (ht : (t : ℝ) ∈ φ.openTimes) : φ.dim = 4 := by
  let conc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)) := hdim.symm ▸ hH
  let S := P.original_strict_past_setting full conc
  obtain ⟨σ,hσ,ι,_,K,_,_,_,mass⟩ :=
    P.exists_original_atlas_of_full_mass_for_every_later_pole hdim full hpole hH h17 hthree
  have hI : (P.originalOpenPairs none).times.OrdConnected := by
    rw [P.originalOpenPairs_times full none]
    exact ordConnected_Iio
  have hIl : ∀ s ∈ (P.originalOpenPairs none).times,
      ∃ r ∈ (P.originalOpenPairs none).times, r < s := by
    intro s hs
    have hs' : s < h := (congrArg (fun A : Set ℝ => s ∈ A)
      (P.originalOpenPairs_times full none)).mp hs
    refine ⟨s - 1, ?_, by linarith⟩
    apply (congrArg (fun A : Set ℝ => s - 1 ∈ A)
      (P.originalOpenPairs_times full none)).mpr
    change s - 1 < h
    linarith
  apply regular_pole_dim_eq_of_full_mass_earlier_atlases hI hIl
    (S.hConcentrated none) (S.isAlmostAlwaysIntrinsic none) φ p t ht 4
  intro s before
  let ι' := {i : ι // (s : ℝ) ∈ interior (K i).lim.times}
  let s' : Iio h := ⟨s,s.2.1⟩
  let t' : Q.times := ⟨t,t.2.2⟩
  refine ⟨ι', (fun i => (K i.val).lim), (fun i => interior_subset i.property), ?_, ?_⟩
  · intro i q
    exact (P.original_strict_past_chart_dimension σ (K i.val)
      (interior_subset i.property) q).trans hdim
  · exact (mass s').2 t' before (φ.slice ⟨t,ht.1⟩ p)

end RicciFlow.VolumeDichotomy.Closing
