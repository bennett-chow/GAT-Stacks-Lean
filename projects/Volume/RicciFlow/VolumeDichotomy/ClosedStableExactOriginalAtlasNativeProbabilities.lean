/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCharacteristicOriginalAtlasWithSmoothImage
import RicciFlow.VolumeDichotomy.ClosedOriginalAllPoleAtlasMass
import RicciFlow.VolumeDichotomy.ClosedOriginalAtlasSliceRange
import RicciFlow.VolumeDichotomy.ClosedOriginalProbabilityOnCoveredClockFiber
import RicciFlow.VolumeDichotomy.FullBamlerThreeSplitUnitRadius

/-! # One exact stable original atlas and its native probability fibers

The final extraction, chart family and entire image are fixed before any slice
or pole. Native slice and covered-spacetime dimensions are literally finrank E.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Function MeasureTheory Topology TopologicalSpace DifferentialGeometry
open RicciFlow.Geometry RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] borelOf
private local instance {X : Type*} [TopologicalSpace X] (V : Opens X) :
    MeasurableSpace V := borel V

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- One original-row cohort, its exact stable smooth image, and the actual
probabilities on the native physical clock fibers of that very chart family. -/
structure StableExactOriginalProbabilityAtlas (full : Q.times = Iic h)
    (conc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E))) where
  subsequence : ℕ → ℕ
  strictMono : StrictMono subsequence
  index : Type
  countable : Countable index
  charts : index → ConvergenceChart (fun o => P.originalOpenPairs (o.map subsequence))
    (P.originalOpenComparison.reindex (Option.map subsequence)) ∅
  stable : ∀ κ : ℕ → ℕ, StrictMono κ →
    P.originalSelectedSmoothLocus full conc (subsequence ∘ κ) =
      P.originalSelectedSmoothLocus full conc subsequence
  exactImage : (⋃ i, range (charts i).lim.toSpaceTime) =
    P.originalSelectedSmoothLocus full conc subsequence
  covers : ∀ z ∈ P.originalSelectedSmoothLocus full conc subsequence,
    ∃ i, ∃ w : (charts i).lim.Carrier,
      ∃ ht : (z.time : ℝ) ∈ interior (charts i).lim.times,
        (charts i).lim.toSpaceTime (w, ⟨_, interior_subset ht⟩) = z
  transitions : ∀ i j, TransitionsTendstoId (charts i) (charts j)
  heatKernels : ∀ i j, HeatKernelPairTendsto (charts i) (charts j)
  timewise : ∀ i, TimewiseTendsto (charts i)
  openTimes : ∀ i, IsOpen (charts i).lim.times
  masses : ∀ s : Iio h,
    let τ : Q.times := ⟨s, full.ge (mem_Iic.mpr s.2.le)⟩
    let U : Set (Q.flow.Slice τ) :=
      ⋃ j : {i // (s : ℝ) ∈ interior (charts i).lim.times},
        range ((charts j.val).lim.slice ⟨s, interior_subset j.property⟩)
    (Q.conjugate.probability τ : Measure (Q.flow.Slice τ)) U = 1 ∧
      ∀ (t : Q.times) (st : τ < t) (x : Q.flow.Slice t),
        Q.flow.kernel τ t st.le x U = 1
  e : (s : Iio h) → P.originalAtlasSliceDomain subsequence charts s
      (Module.finrank ℝ E) →
    CoveredRegularSpacetime (P.originalOpenPairs none).flow
      (range fun i => (charts i).lim) (Module.finrank ℝ E)
  m : Iio h → Measure (CoveredRegularSpacetime (P.originalOpenPairs none).flow
    (range fun i => (charts i).lim) (Module.finrank ℝ E))
  fibers : ∀ s : Iio h,
    let F := (P.originalOpenPairs none).flow
    let τ : Q.times := ⟨s, full.ge (mem_Iic.mpr s.2.le)⟩
    let τo : (P.originalOpenPairs none).times := ⟨s, s.2, τ.2⟩
    let V := P.originalAtlasSliceDomain subsequence charts s (Module.finrank ℝ E)
    let native (y : V) := SliceManifold.toSlice (F := F) τo.2 y.val
    IsClosedEmbedding (e s) ∧
      (∀ y, CoveredRegularSpacetime.nativePoint (e s y) =
        ((y.val : SliceManifold F s (Module.finrank ℝ E)) : F.regularPart)) ∧
      range (e s) = {z | CoveredSpacetime.clock z = (s : ℝ)} ∧
      IsProbabilityMeasure (m s) ∧ m s {z | CoveredSpacetime.clock z = (s : ℝ)} = 1 ∧
      (Q.conjugate.probability τ : Measure (Q.flow.Slice τ)) (range native) = 1 ∧
      (m s).comap (e s) =
        (Q.conjugate.probability τ : Measure (Q.flow.Slice τ)).comap native ∧
      ((Q.conjugate.probability τ : Measure (Q.flow.Slice τ)).comap native).map (e s) = m s ∧
      ∀ (t : Q.times) (st : τ < t) (x : Q.flow.Slice t),
        Q.flow.kernel τ t st.le x (range native) = 1

/-- The full published closed-flow Proposition 17.1 supplies the two regularity
projections. One final original extraction and the same K supply every field,
including exact entire-chart image equality and all native finrank fibers. -/
theorem exists_original_stable_exact_probability_atlas
    (dim : Module.finrank ℝ E = 4) (full : Q.times = Iic h)
    (pole : Q.HasSingletonSlice h)
    (conc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (h17 : BamlerCurvatureRadiusStatement E N) :
    Nonempty (P.StableExactOriginalProbabilityAtlas full conc) := by
  let conc4 : Q.flow.IsHConcentrated (bamlerHn 4) := dim ▸ conc
  obtain ⟨σ, mono, stable, mass⟩ :=
    P.exists_original_stable_smooth_locus_full_mass_at_every_slice dim full pole conc4
      h17.toUnitSplitStatic h17.toClosedPastThreeSplitUnitRegularity
  obtain ⟨κ, km, ι, count, K, image, cover, trans, heat, time, op⟩ :=
    P.exists_original_comparison_atlas_with_exact_smooth_image full conc σ mono
  let ρ := σ ∘ κ
  have same := stable κ km
  have stableFinal : ∀ ν : ℕ → ℕ, StrictMono ν →
      P.originalSelectedSmoothLocus full conc (ρ ∘ ν) =
        P.originalSelectedSmoothLocus full conc ρ := by
    intro ν hm
    exact (stable (κ ∘ ν) (km.comp hm)).trans same.symm
  have imageFinal : (⋃ i, range (K i).lim.toSpaceTime) =
      P.originalSelectedSmoothLocus full conc ρ := image.trans same.symm
  have coverFinal : ∀ z ∈ P.originalSelectedSmoothLocus full conc ρ,
      ∃ i, ∃ w : (K i).lim.Carrier,
        ∃ ht : (z.time : ℝ) ∈ interior (K i).lim.times,
          (K i).lim.toSpaceTime (w, ⟨_, interior_subset ht⟩) = z := by
    intro z hz
    exact cover z (same ▸ hz)
  have massFinal : ∀ s : Iio h,
      let τ : Q.times := ⟨s, full.ge (mem_Iic.mpr s.2.le)⟩
      let U : Set (Q.flow.Slice τ) :=
        ⋃ j : {i // (s : ℝ) ∈ interior (K i).lim.times},
          range ((K j.val).lim.slice ⟨s, interior_subset j.property⟩)
      (Q.conjugate.probability τ : Measure (Q.flow.Slice τ)) U = 1 ∧
        ∀ (t : Q.times) (st : τ < t) (x : Q.flow.Slice t),
          Q.flow.kernel τ t st.le x U = 1 := by
    intro s τ U
    let smooth (y : Q.flow.Slice τ) :=
      (⟨⟨s, s.2, τ.2⟩, y⟩ : (P.originalOpenPairs none).flow.SpaceTime) ∈
        P.originalSelectedSmoothLocus full conc σ
    have incl (y : Q.flow.Slice τ) (hy : smooth y) : y ∈ U := by
      obtain ⟨i, w, ht, he⟩ := cover _ hy
      exact mem_iUnion.mpr ⟨⟨i, ht⟩, w, eq_of_heq (SpaceTime.mk.inj he).2⟩
    have massOf (μ : Measure (Q.flow.Slice τ)) [IsProbabilityMeasure μ]
        (hμ : ∀ᵐ y ∂μ, smooth y) : μ U = 1 := by
      have equal : U =ᵐ[μ] univ := hμ.mono fun y hy =>
        propext ⟨fun _ => mem_univ y, fun _ => incl y hy⟩
      exact (measure_congr equal).trans measure_univ
    obtain ⟨hμ, hk⟩ := mass s
    refine ⟨massOf _ hμ, ?_⟩
    intro t st x
    let : IsProbabilityMeasure (Q.flow.kernel τ t st.le x) :=
      (Q.flow.kernelProbability τ t st.le x).property
    exact massOf _ (hk t st x)
  let F := (P.originalOpenPairs none).flow
  let n := Module.finrank ℝ E
  let τ (s : Iio h) : Q.times := ⟨s, full.ge (mem_Iic.mpr s.2.le)⟩
  let τo (s : Iio h) : (P.originalOpenPairs none).times := ⟨s, s.2, (τ s).2⟩
  let V (s : Iio h) := P.originalAtlasSliceDomain ρ K s n
  let native (s : Iio h) (y : V s) := SliceManifold.toSlice (F := F) (τo s).2 y.val
  have rangeEq (s : Iio h) :=
    P.original_atlas_slice_range ρ K (τo s) (n := n) rfl
  have fullMass (s : Iio h) :
      (Q.conjugate.probability (τ s) : Measure (Q.flow.Slice (τ s))) (range (native s)) = 1 :=
    (congrArg (Q.conjugate.probability (τ s) : Measure (Q.flow.Slice (τ s)))
      (rangeEq s)).trans (massFinal s).1
  have concentration := (P.original_strict_past_setting full conc).hConcentrated none
  choose e m closed pts fiber prob supported pull push using fun s : Iio h =>
    P.exists_covered_distinguished_probability_on_physical_slice full ρ K concentration (τo s) n
      (fullMass s)
  refine ⟨{
    subsequence := ρ, strictMono := mono.comp km, index := ι, countable := count,
    charts := K, stable := stableFinal, exactImage := imageFinal, covers := coverFinal,
    transitions := trans, heatKernels := heat, timewise := time, openTimes := op,
    masses := massFinal, e := e, m := m, fibers := ?_ }⟩
  intro s
  refine ⟨closed s, pts s, fiber s, prob s, supported s, fullMass s, pull s, push s, ?_⟩
  intro t st x
  exact (congrArg (Q.flow.kernel (τ s) t st.le x) (rangeEq s)).trans ((massFinal s).2 t st x)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
