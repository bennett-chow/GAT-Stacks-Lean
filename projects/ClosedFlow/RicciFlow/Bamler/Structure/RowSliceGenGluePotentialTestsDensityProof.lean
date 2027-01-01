/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceGenGluePotentialTestsProof
import RicciFlow.Bamler.Structure.RowSliceGenGlueKernelSliceBoundsProof
import RicciFlow.Bamler.Structure.RowSliceGenGlueRicciDecayProof

/-! # The slice density child of the slice test convergence, over the slice transitions

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31(a), (f),
l.5430); Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.4552–4561.

`rowSliceGluePotentialTestsDensityGen_of_sliceTransition` proves the frozen
`RowSliceGluePotentialTestsDensityStatementGen E n k Δ` (`RowSliceGenGluePotentialTestsProof.lean`)
over the open child `RowSliceGlueSliceTransitionStatementGen E n k Δ`
(`RowSliceGenGlueKernelSliceBoundsProof.lean`).

*Proof.* Every point `z` of `ℛ_{-a}` is `φ(w, -a)` for a regular chart `φ` with `-a` in its
open times (`toSliceManifold_pointAt`). Take the chart `c'` of `φ` at `w` and a closed ball
`B ⊆ c'.target` around `c' w`. On `B`, the `C⁰` parts of the time variation child
(`Kᵢ(Fᵢ ·, tᵢ) - Kᵢ(Fᵢ ·, -a) → 0`, from the slice transitions through
`rowSliceGlueKernelSliceBoundsGen_of_sliceTransition` and
`rowSliceGluePotentialTimeVariationGen_of_kernelSliceBounds`) and of the proved slice density
child (`Kᵢ(Fᵢ ·, -a) → v^∞`, `rowSliceGluePotentialSliceDensityGen`) add up to uniform
convergence `Kᵢ(Fᵢ ·, tᵢ) → v^∞`. The image of the open ball under `φ(c'⁻¹ ·, -a)` is a
neighbourhood of `z` (`isOpenEmbedding_toSliceManifold`), so the convergence is locally uniform
on `ℛ_{-a}`, hence uniform on compacta.

The final section assembles `RowSliceGluePotentialTestsStatementGen` and
`RowSliceGluePotentialStatementGen` over the three open leaves
`RowSliceGlueSliceTransitionStatementGen`, `RowSliceGlueRicciBoundsStatementGen` and
`RowSliceGlueRicciL2DecayStatementGen`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Uniform convergence from a vanishing difference** (generic): if `Fᵢ - Gᵢ → 0` and
`Gᵢ → g` uniformly on `s`, then `Fᵢ → g` uniformly on `s`. -/
theorem tendstoUniformlyOn_of_sub_tendsto_zero {α : Type*} {F G : ℕ → α → ℝ} {g : α → ℝ}
    {s : Set α} (h1 : TendstoUniformlyOn (fun i x => F i x - G i x) (fun _ => 0) atTop s)
    (h2 : TendstoUniformlyOn G g atTop s) : TendstoUniformlyOn F g atTop s := by
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h1 (ε / 2) (half_pos hε),
    Metric.tendstoUniformlyOn_iff.1 h2 (ε / 2) (half_pos hε)] with i hi1 hi2 x hx
  have e1 := hi1 x hx
  have e2 := hi2 x hx
  rw [Real.dist_eq, abs_lt] at e1 e2 ⊢
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]

/-- **The slice density child over the slice transitions.** See the module docstring. -/
theorem rowSliceGluePotentialTestsDensityGen_of_sliceTransition {n k Δ : ℕ}
    (hST : RowSliceGlueSliceTransitionStatementGen.{u} E n k Δ) :
    RowSliceGluePotentialTestsDensityStatementGen.{u} E n k Δ := by
  intro hdim hn0 hWA A X δ yr hrows htime hself φ hφ R hR hfc hRb hR0 C hCc hCs hconv t hage a
    ha hA b M hb hlt hS hI hIn hcompat κ hκ D hmem K hK
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hTV := rowSliceGluePotentialTimeVariationGen_of_kernelSliceBounds
    (rowSliceGlueKernelSliceBoundsGen_of_sliceTransition hST) hdim hn0 hWA A X δ yr hrows htime
    hself φ hφ R hR hfc hRb hR0 C hCc hCs hconv t hage a ha hA b M hb hlt hS hI hIn hcompat κ hκ
    D hmem
  have hSD := rowSliceGluePotentialSliceDensityGen (n := n) (k := k) (Δ := Δ) hdim hn0 hWA A X δ
    yr hrows htime hself φ hφ R hR hfc hRb hR0 C hCc hCs hconv t hage a ha hA b M hb hlt hS hI
    hIn hcompat κ hκ D hmem
  refine (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1 ?_
  refine TendstoLocallyUniformly.tendstoLocallyUniformlyOn
    (tendstoLocallyUniformly_of_forall_exists_nhds fun z => ?_)
  obtain ⟨φc, ht, hn, w, hw⟩ : ∃ (φc : R.flow.RegularChart) (ht : -a ∈ φc.openTimes)
      (hn : φc.dim = n) (w : φc.Carrier), φc.toSliceManifold ht hn w = z :=
    ⟨_, _, _, _, z.toSliceManifold_pointAt⟩
  let c' := chartAt (EuclideanSpace ℝ (Fin φc.dim)) w
  have hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin φc.dim)) φc.Carrier := chart_mem_atlas _ w
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 c'.open_target (c' w) (mem_chart_target _ w)
  have hBt : Metric.closedBall (c' w) (r / 2) ⊆ c'.target :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
  have hBc : IsCompact (Metric.closedBall (c' w) (r / 2)) := isCompact_closedBall _ _
  have h1 := tendstoUniformlyOn_of_mapCPConvergenceOn_zero
    (hTV φc ht hn c' hc' _ hBc hBt 0)
  have h2 := tendstoUniformlyOn_of_mapCPConvergenceOn_zero
    (hSD φc ht hn c' hc' _ hBc hBt 0)
  have hB := tendstoUniformlyOn_of_sub_tendsto_zero h1 h2
  have hO : IsOpen (c'.source ∩ c' ⁻¹' Metric.ball (c' w) (r / 2)) :=
    c'.isOpen_inter_preimage Metric.isOpen_ball
  refine ⟨φc.toSliceManifold ht hn '' (c'.source ∩ c' ⁻¹' Metric.ball (c' w) (r / 2)),
    ((φc.isOpenEmbedding_toSliceManifold ht hn).isOpenMap _ hO).mem_nhds
      ⟨w, ⟨mem_chart_source _ w, Metric.mem_ball_self (half_pos hr)⟩, hw⟩, ?_⟩
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε =>
    (Metric.tendstoUniformlyOn_iff.1 hB ε hε).mono fun i hi => ?_
  rintro _ ⟨v, ⟨hv, hvb⟩, rfl⟩
  have hiv := hi (c' v) (Metric.ball_subset_closedBall hvb)
  rw [c'.left_inv hv] at hiv
  exact hiv

/-! ## The closure of the slice potential child over its open leaves -/

/-- **The slice metric child over the two Ricci leaves** (Ricci decay → time variation →
fixed time → regular chart → slice metric). -/
theorem rowSliceGlueMetricGen_of_ricciLeaves {n k Δ : ℕ}
    (hB : RowSliceGlueRicciBoundsStatementGen.{u} E n k Δ)
    (hL : RowSliceGlueRicciL2DecayStatementGen.{u} E n k Δ) :
    RowSliceGlueMetricStatementGen.{u} E n k Δ :=
  rowSliceGlueMetricGen_of_regularChart
    (rowSliceGlueMetricRegularChartGen_of_fixedTime
      (rowSliceGlueMetricFixedTimeGen_of_timeVariation
        (rowSliceGlueMetricTimeVariationGen_of_ricciDecay
          (rowSliceGlueRicciDecayGen_of_children hB hL))))

/-- **The slice test convergence child over its open leaves.** -/
theorem rowSliceGluePotentialTestsGen_of_leaves {n k Δ : ℕ}
    (hST : RowSliceGlueSliceTransitionStatementGen.{u} E n k Δ)
    (hB : RowSliceGlueRicciBoundsStatementGen.{u} E n k Δ)
    (hL : RowSliceGlueRicciL2DecayStatementGen.{u} E n k Δ) :
    RowSliceGluePotentialTestsStatementGen.{u} E n k Δ :=
  rowSliceGluePotentialTestsGen_of_metric_density (rowSliceGlueMetricGen_of_ricciLeaves hB hL)
    (rowSliceGluePotentialTestsDensityGen_of_sliceTransition hST)

/-- **The regular-chart slice potential child over the slice transitions.** -/
theorem rowSliceGluePotentialRegularChartGen_of_sliceTransition {n k Δ : ℕ}
    (hST : RowSliceGlueSliceTransitionStatementGen.{u} E n k Δ) :
    RowSliceGluePotentialRegularChartStatementGen.{u} E n k Δ :=
  rowSliceGluePotentialRegularChartGen_of_children
    (rowSliceGluePotentialTimeVariationGen_of_kernelSliceBounds
      (rowSliceGlueKernelSliceBoundsGen_of_sliceTransition hST))
    rowSliceGluePotentialSliceDensityGen

/-- **The slice potential child over its open leaves**: the slice transitions and the two Ricci
leaves. -/
theorem rowSliceGluePotentialGen_of_leaves {n k Δ : ℕ}
    (hST : RowSliceGlueSliceTransitionStatementGen.{u} E n k Δ)
    (hB : RowSliceGlueRicciBoundsStatementGen.{u} E n k Δ)
    (hL : RowSliceGlueRicciL2DecayStatementGen.{u} E n k Δ) :
    RowSliceGluePotentialStatementGen.{u} E n k Δ :=
  rowSliceGluePotentialGen_of_children (rowSliceGluePotentialRegularChartGen_of_sliceTransition hST)
    (rowSliceGluePotentialTestsGen_of_leaves hST hB hL)

end RicciFlow.Bamler.Structure
