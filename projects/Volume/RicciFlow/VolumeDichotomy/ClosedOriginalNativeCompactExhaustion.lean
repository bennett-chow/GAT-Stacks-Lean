/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalCompactComparisonOnNativeAtlas
import RicciFlow.VolumeDichotomy.ClosedOriginalAtlasWholeNativeSlice
import RicciFlow.VolumeDichotomy.RegularSliceComparisonOnAmbientOpen
import RicciFlow.VolumeDichotomy.ClosedRegularChartEntropyReference

/-! # Physical forward embeddings on fixed neighborhoods of compact native sets -/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf
private local instance {X : Type*} [TopologicalSpace X] (U : Opens X) : MeasurableSpace U := borel U
private local instance {X : Type*} [TopologicalSpace X] (U : Opens X) : BorelSpace U := ⟨rfl⟩

/-- On one extraction chosen before the native time, point and compact set, every compact
subset of every native regular slice lies in one metric and compact-mass comparison domain. -/
theorem original_native_compact_exhaustion_of_regular_chart_entropy
    (dim : Module.finrank ℝ E = 4) (full : Q.times = Iic h) (pole : Q.HasSingletonSlice h)
    (hH : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn 4))
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    (ages : ClosedRegularChartEntropyReference E N) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ t : (P.originalOpenPairs none).times,
      let F := (P.originalOpenPairs none).flow
      let n := Module.finrank ℝ E
      let M := SliceManifold F t n
      letI : SigmaCompactSpace M := SliceManifold.sigmaCompactSpace
        ((P.original_strict_past_setting full (dim.symm ▸ hH)).ordConnected_times none)
        (P.originalOpenPairs_nontrivial full none)
      ∀ (x : M) (C : Set M), IsCompact C →
        ∃ c : RegularSliceComparison (SliceManifold.metric F t n) x (fun i => P.metric i t)
          (P.sliceKernel t) (fun H => ((P.originalOpenPairs none).conjugate.probability t :
            Measure _).real (SliceManifold.toSlice t.2 '' H)), C ⊆ c.domain ∧
          ∃ o, c.seq = fun i => σ (i+o) := by
  classical
  have conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)) :=
    dim.symm ▸ hH
  obtain ⟨σ,hσ,ι,_,K,_,_,_,cover⟩ :=
    P.exists_original_atlas_covering_all_regular_chart_poles dim full pole hH h17 hthree
      (ages dim full pole hH P)
  refine ⟨σ,hσ,?_⟩
  intro t F n M x C compact
  let : SigmaCompactSpace M := SliceManifold.sigmaCompactSpace
    ((P.original_strict_past_setting full conc).ordConnected_times none)
    (P.originalOpenPairs_nontrivial full none)
  let V := P.originalAtlasSliceDomain σ K t n
  let : SigmaCompactSpace V :=
    isSigmaCompact_iff_sigmaCompactSpace.mp (isSigmaCompact_of_isOpen (𝓡 n) V.isOpen)
  have whole : V = ⊤ := P.original_atlas_slice_domain_eq_top_of_cover σ K cover t
  let j (y : M) : V := ⟨y,whole.symm ▸ (show y ∈ (⊤ : Opens M) by trivial)⟩
  have cont : Continuous j := continuous_id.subtype_mk _
  obtain ⟨c,cap,o,seq⟩ := P.original_comparison_covering_compact_native_atlas full conc σ hσ K t
    (j x) (j '' C) (compact.image cont)
  let μ := ((P.originalOpenPairs none).conjugate.probability t : Measure (F.Slice t))
  let e := SliceManifold.toSlice (F := F) (n := n) t.2
  let mass (H : Set M) := μ.real (e '' H)
  obtain ⟨c',same,dom⟩ := RegularSliceComparison.exists_on_ambient_open
    (SliceManifold.metric F t n) V (j x) (fun i => P.metric i t) (P.sliceKernel t) mass
    (fun H => congrArg μ.real (image_image e Subtype.val H).symm) c
  refine ⟨c',?_,o,same.trans seq⟩
  intro y hy
  rw [dom]
  exact ⟨j y,cap (mem_image_of_mem j hy),rfl⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
