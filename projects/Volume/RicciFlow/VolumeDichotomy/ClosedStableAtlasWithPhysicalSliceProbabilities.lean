/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalAllPoleAtlasMass
import RicciFlow.VolumeDichotomy.ClosedOriginalAtlasSliceRange
import RicciFlow.VolumeDichotomy.ClosedOriginalProbabilityOnCoveredClockFiber

/-! # A single stable covered spacetime carries the original probabilities at every earlier time -/
noncomputable section
open RicciFlow.Geometry Topology RicciFlow.Analysis.Heat.SmoothKernel
open Set Filter Function MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.SmoothFlow Bamler.MetricFlow.SmoothConvergence DifferentialGeometry
open scoped Topology Manifold ContDiff NNReal ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] borelOf
private local instance {X : Type*} [TopologicalSpace X] (V : TopologicalSpace.Opens X) :
    MeasurableSpace V := borel V
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- Choose the stable comparison once for all negative-time slices, their native
clock fibers, the original distinguished laws and every later kernel. The pulled-back
measure on each fiber is exactly the measure on the original prescribed chart domain. -/
theorem exists_stable_covered_spacetime_with_original_slice_probabilities
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic h) (hpole : Q.HasSingletonSlice h)
    (hH : Q.flow.IsHConcentrated (bamlerHn 4))
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N) :
    let conc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)) := hdim.symm ▸ hH
    ∃ (σ : ℕ → ℕ) (_ : StrictMono σ) (ι : Type) (_ : Countable ι)
      (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
        (P.originalOpenComparison.reindex (Option.map σ)) ∅),
      (∀ κ : ℕ → ℕ, StrictMono κ →
        P.originalSelectedSmoothLocus full conc (σ ∘ κ) =
          P.originalSelectedSmoothLocus full conc σ) ∧
      (∀ z ∈ P.originalSelectedSmoothLocus full conc σ,
        ∃ i, ∃ w : (K i).lim.Carrier, ∃ ht : (z.time : ℝ) ∈ interior (K i).lim.times,
          (K i).lim.toSpaceTime (w, ⟨_, interior_subset ht⟩) = z) ∧
      (∀ i j, TransitionsTendstoId (K i) (K j)) ∧ (∀ i j, HeatKernelPairTendsto (K i) (K j)) ∧
      (∀ i, TimewiseTendsto (K i)) ∧
      let F := (P.originalOpenPairs none).flow
      let X := CoveredRegularSpacetime F (range fun j => (K j).lim) 4
      let τ (s : Iio h) : Q.times := ⟨s, full.ge (mem_Iic.mpr s.2.le)⟩
      let τo (s : Iio h) : (P.originalOpenPairs none).times := ⟨s, s.2, (τ s).2⟩
      let V (s : Iio h) := P.originalAtlasSliceDomain σ K s 4
      let native (s : Iio h) (y : V s) := SliceManifold.toSlice (F := F) (τo s).2 y.val
      ∃ (e : (s : Iio h) → V s → X) (m : Iio h → Measure X), ∀ s,
        IsClosedEmbedding (e s) ∧ (∀ y, CoveredRegularSpacetime.nativePoint (e s y) =
          ((y.val : SliceManifold F s 4) : F.regularPart)) ∧
        range (e s) = {z | CoveredSpacetime.clock z = s} ∧ IsProbabilityMeasure (m s) ∧
        m s {z | CoveredSpacetime.clock z = s} = 1 ∧
        (m s).comap (e s) = (Q.conjugate.probability (τ s) : Measure (Q.flow.Slice (τ s))).comap
          (native s) ∧
        ((Q.conjugate.probability (τ s) : Measure (Q.flow.Slice (τ s))).comap
          (native s)).map (e s) = m s ∧
        ∀ (t : Q.times) (st : τ s < t) (x : Q.flow.Slice t),
          Q.flow.kernel (τ s) t st.le x (range (native s)) = 1 := by
  intro conc
  obtain ⟨σ, mono, ι, count, K, stable, cover, tr, heat, time, mass⟩ :=
    P.exists_original_stable_covering_atlas_of_full_mass hdim full hpole hH h17 hthree
  refine ⟨σ, mono, ι, count, K, stable, cover, tr, heat, time, ?_⟩
  intro F X τ τo V native
  have rangeEq (s : Iio h) := P.original_atlas_slice_range σ K (τo s) hdim
  have fullMass (s : Iio h) : (Q.conjugate.probability (τ s) : Measure (Q.flow.Slice (τ s)))
      (range (native s)) = 1 :=
    (congrArg (Q.conjugate.probability (τ s) : Measure (Q.flow.Slice (τ s)))
      (rangeEq s)).trans (mass s).1
  have concentration := (P.original_strict_past_setting full conc).hConcentrated none
  choose e m closed pts fiber prob supported pull push using fun s : Iio h =>
    P.exists_covered_distinguished_probability_on_physical_slice full σ K concentration (τo s) 4
      (fullMass s)
  refine ⟨e, m, fun s => ⟨closed s, pts s, fiber s, prob s, supported s, pull s, push s, ?_⟩⟩
  intro t st x
  exact (congrArg (Q.flow.kernel (τ s) t st.le x) (rangeEq s)).trans ((mass s).2 t st x)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
