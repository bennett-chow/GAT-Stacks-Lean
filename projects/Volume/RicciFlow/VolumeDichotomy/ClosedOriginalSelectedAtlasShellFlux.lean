/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientShellFlux
import RicciFlow.VolumeDichotomy.ClosedOriginalChartRadiusZeroMass
import RicciFlow.VolumeDichotomy.ClosedOriginalSelectedChartSmoothLocus
import RicciFlow.VolumeDichotomy.ClosedOriginalAtlasSliceDomain

/-! # Flux supported between positive physical chart-radius levels

The single selected closed presentation supplies the smooth locus for volume
comparison and the small-radius representatives for counting. Both properties
follow from the same radius at the same chart coordinate.
-/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.SmoothFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

private theorem selected_shell_witness
    (full : Q.times = Iic h) (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (hpole : Q.HasSingletonSlice h) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (stable : ∀ κ : ℕ → ℕ, StrictMono κ →
      P.originalSelectedSmoothLocus full hH (σ ∘ κ) = P.originalSelectedSmoothLocus full hH σ)
    (K : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (t : Iio h) (y : K.lim.Carrier) (ht : (t : ℝ) ∈ K.lim.times) (r : ℝ≥0)
    (rad : P.originalAncientChartRadius σ K t y ∈ Ioo 0 (r : ℝ≥0∞))
    (z : (Q.restrict (Iio_subset_Iic_self (a := h))).flow.SpaceTime)
    (eqn : K.lim.toSpaceTime (y,⟨t,ht⟩) = z) :
    let Z := P.subsequence σ hσ.tendsto_atTop
    z ∈ Z.originalOpenSmoothLocus full hH ∧
      ∃ Y : ∀ o, (Z.poleRows o).flow.SpaceTime,
        @Eq Q.flow.SpaceTime (Y none) (⟨⟨z.time,z.time.2.2⟩,z.point⟩ : Q.flow.SpaceTime) ∧
        Z.comparison.PointConvergesWithin (fun o => (Y o).time) (fun o => (Y o).point) ∅ ∧
        limsup (fun i => Z.rowCurvatureRadius i (Y (some i))) atTop < r := by
  subst z
  intro Z
  let τ : (Q.restrict (Iio_subset_Iic_self (a := h))).times :=
    ⟨t,t.2,full.ge (mem_Iic.mpr t.2.le)⟩
  have regular := P.original_subsequence_smooth_of_positive_atlas_radius full hH hpole σ hσ
    stable K τ y ht rad.1
  obtain ⟨Y,atPoint,conv,lim⟩ := P.original_chart_radius_has_closed_representatives
    full σ hσ K y ⟨t,ht⟩
  exact ⟨regular,Y,atPoint,conv,lim.trans_lt rad.2⟩

/-- The ordinary shell flux with its allowed support specified on the fixed physical flow. -/
def regularSliceShellFlux (h : ℝ) {I : Set ℝ} (F : MetricFlow.{u} I)
    (S : ℝ≥0 → Set F.SpaceTime) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∃ c : ℝ≥0, 0 < c ∧ ∀ r : ℝ≥0, 0 < r → r < 1 →
    ∀ (t : Iio h) (V : Opens (SliceManifold F t 4)) [SigmaCompactSpace V]
      (f : V → ℝ) (D : ℝ), Continuous f → 0 ≤ D → (∀ x ∈ support f, |f x| ≤ D / (r : ℝ)) →
      (∀ x ∈ support f, (SliceManifold.val x.val).val ∈ S (c*r)) →
      let m := (SliceManifold.metric F t 4).restrictOpen V
      let μ := riemannianVolumeMeasure (𝓡 4) V m
      Integrable f μ ∧ |∫ x, f x ∂μ| ≤ (D*B) * Real.sqrt r

private theorem shellFlux_mono {h : ℝ} {I : Set ℝ} (F : MetricFlow.{u} I)
    {S U : ℝ≥0 → Set F.SpaceTime}
    (estimate : regularSliceShellFlux h F S) (sub : ∀ r, U r ⊆ S r) :
    regularSliceShellFlux h F U := by
  obtain ⟨B,hB,c,hc,est⟩ := estimate
  refine ⟨B,hB,c,hc,fun r hr h1 t V inst f D hf hD cost active =>
    @est r hr h1 t V inst f D hf hD cost fun x hx => sub _ (active x hx)⟩

private theorem canonical_open_slice_flux
    (full : Q.times = Iic h) (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (hdim : Module.finrank ℝ E = 4) (hpole : Q.HasSingletonSlice h)
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    (p : Q.flow.Slice ⟨h, full.ge (mem_Iic.mpr le_rfl)⟩) (s : Iio h) (A : ℝ≥0) :
    let F := (Q.restrict (Iio_subset_Iic_self (a := h))).flow
    let past (z : F.SpaceTime) : (closedLimitStrictPast Q full).SpaceTime :=
      ⟨⟨z.time,z.time.2.1⟩,z.point⟩
    regularSliceShellFlux h F (fun r => {z | z ∈ P.originalOpenSmoothLocus full hH ∧
      past z ∈ closedPastPoleCoverWindow Q full p s A ∧
      ∃ Y : ∀ o, (P.poleRows o).flow.SpaceTime, @Eq Q.flow.SpaceTime (Y none)
        (⟨⟨z.time,z.time.2.2⟩,z.point⟩ : Q.flow.SpaceTime) ∧
        P.comparison.PointConvergesWithin (fun o => (Y o).time) (fun o => (Y o).point) ∅ ∧
        limsup (fun i => P.rowCurvatureRadius i (Y (some i))) atTop < r}) :=
  P.original_ancient_open_slice_flux_of_small_row_limsup full hH hdim hpole h17 hthree p s A

/-- The shell estimate on the selected atlas requires only the actual chart
radius, the terminal-pole window and the ordinary pointwise flux bound. -/
theorem original_selected_atlas_shell_flux
    (full : Q.times = Iic h) (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (hdim : Module.finrank ℝ E = 4) (hpole : Q.HasSingletonSlice h)
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (stable : ∀ κ : ℕ → ℕ, StrictMono κ →
      P.originalSelectedSmoothLocus full hH (σ ∘ κ) = P.originalSelectedSmoothLocus full hH σ)
    {ι : Type*} (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (p : Q.flow.Slice ⟨h, full.ge (mem_Iic.mpr le_rfl)⟩) (s : Iio h) (A : ℝ≥0) :
    let F := (Q.restrict (Iio_subset_Iic_self (a := h))).flow
    let past (z : F.SpaceTime) : (closedLimitStrictPast Q full).SpaceTime :=
      ⟨⟨z.time,z.time.2.1⟩,z.point⟩
    regularSliceShellFlux h F (fun r => {z | past z ∈ closedPastPoleCoverWindow Q full p s A ∧
      ∃ j, ∃ y : (K j).lim.Carrier, ∃ ht : z.time.val ∈ (K j).lim.times,
        (K j).lim.toSpaceTime (y,⟨z.time.val,ht⟩) = z ∧
          P.originalAncientChartRadius σ (K j) z.time.val y ∈ Ioo 0 (r : ℝ≥0∞)}) := by
  intro F past
  apply shellFlux_mono F ((P.subsequence σ hσ.tendsto_atTop).canonical_open_slice_flux
    full hH hdim hpole h17 hthree p s A)
  rintro r z ⟨window,j,y,ht,eqn,rad⟩
  have witness := P.selected_shell_witness full hH hpole σ hσ stable (K j)
    ⟨z.time,z.time.2.1⟩ y ht r rad z eqn
  exact ⟨witness.1,window,witness.2⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
