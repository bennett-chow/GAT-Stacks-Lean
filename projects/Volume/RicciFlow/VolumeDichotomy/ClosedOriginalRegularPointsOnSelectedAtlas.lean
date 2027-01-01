/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashOriginalDimension
import RicciFlow.VolumeDichotomy.ClosedOriginalSmoothFromActualEntropy

/-! # One original atlas covering every regular chart pole from small-age entropy -/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open Bamler.SmoothFlow
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- The same countable family and rows cover every occupied regular chart at every
relative-interior pole time. This strengthens full heat mass to pointwise coverage
when each genuine four-dimensional chart admits a sufficiently good entropy age. -/
theorem exists_original_atlas_covering_all_regular_chart_poles
    (dim : Module.finrank ℝ E = 4) (full : Q.times = Iic h) (pole : Q.HasSingletonSlice h)
    (hH : Q.flow.IsHConcentrated (bamlerHn 4)) (h17 : BamlerUnitSplitStaticStatement E N)
    (hthree : ClosedPastThreeSplitUnitRegularity E N) :
    let F := (P.originalOpenPairs none).flow
    let I := (P.originalOpenPairs none).times
    (∀ ε : ℝ, 0 < ε → ∀ (φ : F.RegularChart) (q : φ.Carrier) (t : φ.times),
      t.val ∈ φ.openTimes → φ.dim = 4 →
      let z := φ.toSpaceTime (q, t)
      ∃ s : I, ∃ hst : s < z.time,
        -ε / 2 ≤ (∫ y, -Real.log (F.regularPartHeatKernel z ⟨s, y⟩) -
          2 * Real.log (4 * Real.pi * ((z.time : ℝ) - s)) ∂F.kernel s z.time hst.le z.point) - 2) →
    ∃ (σ : ℕ → ℕ) (_ : StrictMono σ) (ι : Type) (_ : Countable ι)
      (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
        (P.originalOpenComparison.reindex (Option.map σ)) ∅),
      (∀ i j, TransitionsTendstoId (K i) (K j)) ∧ (∀ i j, HeatKernelPairTendsto (K i) (K j)) ∧
      (∀ i, TimewiseTendsto (K i)) ∧
      ∀ (φ : F.RegularChart) (t : φ.times) (_ : t.val ∈ φ.openTimes) (q : φ.Carrier),
        ∃ i, ∃ w : (K i).lim.Carrier, ∃ hi : t.val ∈ interior (K i).lim.times,
          (K i).lim.toSpaceTime (w, ⟨t, interior_subset hi⟩) = φ.toSpaceTime (q, t) := by
  intro F I ages
  have conc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)) := dim.symm ▸ hH
  obtain ⟨σ,hσ,ι,hι,K,_,cover,tr,heat,tw,mass⟩ :=
    P.exists_original_stable_covering_atlas_of_full_mass dim full pole hH h17 hthree
  obtain ⟨ε,pos,regular⟩ := exists_original_smooth_locus_threshold_of_actual_potential_mean E N
  refine ⟨σ,hσ,ι,hι,K,tr,heat,tw,?_⟩
  intro φ t ht q
  let z := φ.toSpaceTime (q,t)
  have localDim := Closing.original_native_regular_chart_dim_four P dim full pole hH h17 hthree
    φ q z.time ht
  obtain ⟨s,hst,ref⟩ := ages ε pos φ q t ht localDim
  apply cover z
  apply regular P full conc pole σ hσ K s z hst
  · exact (mass ⟨s,s.2.1⟩).2 ⟨z.time,z.time.2.2⟩ hst z.point
  · simpa only [dim,Nat.cast_ofNat,show (4 : ℝ) / 2 = 2 by norm_num] using ref

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
