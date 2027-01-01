/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientAtlasNash
import RicciFlow.VolumeDichotomy.ClosedOriginalAllPoleAtlasMass
import RicciFlow.VolumeDichotomy.ClosedOriginalJointPoleRepresentatives
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashActualFloor

/-! # Original same-pole small-age row inputs -/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow Bamler.SmoothFlow DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Topology NNReal ENNReal Manifold ContDiff
namespace RicciFlow.VolumeDichotomy.Closing
universe u v
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}

/-- One actual original atlas and one joint pole lift supply integrability
and a fixed potential floor at every sufficiently small positive age.
The split-static and three-split hypotheses are retained explicitly. -/
theorem original_small_age_potential_rows
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic h) (hpole : Q.HasSingletonSlice h)
    (hH : Q.flow.IsHConcentrated (bamlerHn 4))
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    (z : (P.originalOpenPairs none).flow.SpaceTime) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (s : (P.originalOpenPairs none).times) (before : s.val < (z.time : ℝ)),
        (z.time : ℝ) - s.val < 1 / 4 → 4 * Real.pi * ((z.time : ℝ) - s.val) ≤ 1 →
        let F := (P.originalOpenPairs none).flow
        let μ := F.kernel s z.time before.le z.point
        let pot (y : F.Slice s) := -Real.log (F.regularPartHeatKernel z ⟨s,y⟩) -
          (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * ((z.time : ℝ) - s.val))
        Integrable pot μ ∧ ∀ᵐ y ∂μ, -C ≤ pot y := by
  let conc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)) := hdim.symm ▸ hH
  obtain ⟨σ,hσ,ι,_,K,_,_,_,_,_,mass⟩ :=
    P.exists_original_stable_covering_atlas_of_full_mass hdim full hpole hH h17 hthree
  obtain ⟨X,xs,base,hX,conv,eventual⟩ :=
    P.original_joint_representatives_on_prescribed_rows conc σ hσ z
  obtain ⟨C,hC,floors⟩ :=
    original_transition_potential_floor_at_atlas_points P full conc hpole σ hσ z
  have hI : (P.originalOpenPairs none).times.OrdConnected := by
    rw [P.originalOpenPairs_times full none]
    exact ordConnected_Iio
  have hIl : ∀ s ∈ (P.originalOpenPairs none).times,
      ∃ v ∈ (P.originalOpenPairs none).times, v < s := by
    intro s hs
    have hs' : s < h := (congrArg (fun A : Set ℝ => s ∈ A)
      (P.originalOpenPairs_times full none)).mp hs
    refine ⟨s - 1,?_,by linarith⟩
    apply (congrArg (fun A : Set ℝ => s - 1 ∈ A) (P.originalOpenPairs_times full none)).mpr
    change s - 1 < h
    linarith
  refine ⟨C,hC,?_⟩
  intro s before hgap hsmall F μ pot
  let indices := {i : ι // s.val ∈ interior (K i).lim.times}
  let e (i : indices) : (K i.val).lim.Carrier → F.Slice s :=
    (K i.val).lim.slice ⟨s.val,interior_subset i.property⟩
  let U : Set (F.Slice s) := ⋃ i : indices, range (e i)
  let s₀ : Iio h := ⟨s,s.2.1⟩
  let t₀ : Q.times := ⟨z.time,z.time.2.2⟩
  have hit := (mass s₀).2 t₀ before z.point
  change μ U = 1 at hit
  have : IsProbabilityMeasure μ := (F.markov s z.time before.le).isProbabilityMeasure z.point
  have hacc := isLeftAccumulationTime_of_leftOpen hI hIl s.2
  have hU : IsOpen U := isOpen_iUnion fun i : indices =>
    ((K i.val).lim.isOpenEmbedding_slice (interior_subset i.property) hacc).isOpen_range
  have hmem : ∀ᵐ y ∂μ, y ∈ U :=
    ae_iff.mpr ((prob_compl_eq_zero_iff hU.measurableSet).mpr hit)
  have hLp := (P.original_nash_limit_on_full_mass_ancient_atlas full conc σ hσ
    (fun i : indices => K i.val) s (fun i => i.property) z xs ∅ conv before hpole hit).1.1
  refine ⟨hLp.integrable (by norm_num),?_⟩
  filter_upwards [hmem] with y hy
  obtain ⟨i,p,rfl⟩ := mem_iUnion.mp hy
  have hf := floors (K i.val) s i.property before hgap hsmall p
  change -C ≤ -Real.log (F.regularPartHeatKernel z ⟨s,e i p⟩) -
    (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * ((z.time : ℝ) - s.val)) at hf
  exact hf

end RicciFlow.VolumeDichotomy.Closing
