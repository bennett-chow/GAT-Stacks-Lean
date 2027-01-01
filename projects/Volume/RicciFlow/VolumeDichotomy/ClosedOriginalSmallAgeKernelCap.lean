/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashOriginalCap
import RicciFlow.VolumeDichotomy.ClosedOriginalAllPoleAtlasMass

/-! # A small-age heat kernel upper bound at every regular earlier point -/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open Bamler.SmoothFlow DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- For each prescribed later pole, one constant controls the actual transition
density throughout every earlier regular chart. The original curvature
regularity inputs supply the whole mass on one common earlier atlas. -/
theorem original_regular_kernel_cap_of_closed_regularity (hdim : Module.finrank ℝ E = 4)
    (full : Q.times = Iic h) (terminal : Q.HasSingletonSlice h)
    (hH : Q.flow.IsHConcentrated (bamlerHn 4)) (h17 : BamlerUnitSplitStaticStatement E N)
    (hthree : ClosedPastThreeSplitUnitRegularity E N)
    (z : (P.originalOpenPairs none).flow.SpaceTime) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (τ : (P.originalOpenPairs none).times), (τ : ℝ) < z.time →
      4 * Real.pi * ((z.time : ℝ) - τ) ≤ 1 →
      ∀ (φ : (P.originalOpenPairs none).flow.RegularChart) (ht : (τ : ℝ) ∈ φ.openTimes)
        (p : φ.Carrier), (P.originalOpenPairs none).flow.regularPartHeatKernel z
          (φ.toSpaceTime (p,⟨τ.val,ht.1⟩)) ≤
            Real.exp (C - 2 * Real.log (4 * Real.pi * ((z.time : ℝ) - τ))) := by
  let conc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)) := hdim.symm ▸ hH
  obtain ⟨σ,hσ,ι,_,K,_,_,_,_,_,mass⟩ :=
    P.exists_original_stable_covering_atlas_of_full_mass hdim full terminal hH h17 hthree
  obtain ⟨C,nonneg,cap⟩ := Closing.original_regular_kernel_cap_from_full_mass_earlier_atlas
    P full conc terminal σ hσ z
  refine ⟨C,nonneg,?_⟩
  intro τ before small φ ht p
  have gap : (z.time : ℝ) - τ < 1 / 4 := by
    nlinarith [mul_pos (sub_pos.mpr before)
      (sub_pos.mpr (show 1 < Real.pi from lt_trans (by norm_num : (1 : ℝ) < 3) Real.pi_gt_three))]
  let s : Iio h := ⟨τ,τ.2.1⟩
  let t : Q.times := ⟨z.time,z.time.2.2⟩
  let ι' := {j : ι // (τ : ℝ) ∈ interior (K j).lim.times}
  have hit := (mass s).2 t before z.point
  have b := cap τ before gap small (fun j : ι' => K j.val) (fun j => j.property) hit φ ht p
  simpa only [hdim,Nat.cast_ofNat,show (4 : ℝ) / 2 = 2 by norm_num] using b

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
