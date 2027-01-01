/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueMapsCoreToAlong
import RicciFlow.Bamler.Structure.RowSliceRegularCoreGlueClosed
import RicciFlow.Bamler.Structure.RowSliceGenGluePotentialChart
import RicciFlow.Bamler.Structure.RowSliceGenGlueMetricChartProof
import RicciFlow.Bamler.Structure.RowSliceGenGlueMetricChartTimeVariation
import RicciFlow.Bamler.Structure.RowSliceGenGlueMetricTimeVariationProof
import RicciFlow.Bamler.Structure.RowSliceGenGluePotentialTestsDensityProof
import RicciFlow.Bamler.Structure.RowSliceGenGlueRicciL2DecayProof
import RicciFlow.Bamler.Structure.RowSliceGenGlueSliceTransitionProof
import RicciFlow.Bamler.Structure.RowSliceGenGlueAlongTendstoProof
import RicciFlow.Bamler.Structure.LimitRowRegularStarProved

/-! # The `n = 4` regular-chart children from their dimension-`n` versions

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31,
l.5430); Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.4552–4561 and l.5017
(`ℛ ⊆ ℛ*`).

Bridges (consume-only) from the dimension-`n` statements at `n = 4` to Lane B's `n = 4`
regular-chart children of `RowSliceGlueMetricChart.lean` and `RowSliceGluePotentialChart.lean`:

* `rowSliceGlueMetricRegularChart_of_gen`, `rowSliceGluePotentialRegularChart_of_gen`,
  `rowSliceGluePotentialTests_of_gen`.

The `n = 4` statements quantify over a gluing core `G` along the correspondence
`rowSlabCorrespondenceToLimitRow`; the dimension-`n` ones over glued maps `D` along
`pkbCorrespondence`, with the extra hypothesis `ℛ_{-a} ⊆ ℛ*`. The three differences are closed
as follows:

* the two correspondences are equal (`pkbCorrespondence_eq_rowSlabCorrespondenceToLimitRow`),
  both being heterogeneously equal to `C` over the same type;
* `D` is the unconditional adapter `G.toSpacetimeMapsAlong'`, with the maps of `G`;
* `ℛ_{-a} ⊆ ℛ*` is the isolated step `regularPart_subset_limitRowStar_of_regularStar` with the
  proved `limitRowRegularStar` (`sliceInclusionGen_mem_limitRowStar`), since `-a ∈ (b, 0)`.

The limit potentials agree at `n = 4` (`rowSliceGlueLimitPotentialGen_four`).

Closures: the metric child is proved outright (`rowSliceGlueMetricRegularChart`, with the
proved `rowSliceGlueRicciBounds` and `rowSliceGlueRicciL2Decay`); the potential and test
children, and Lane B's regular core, rest on `RowSliceGlueSliceTransitionStatementGen` (or on
its two generic children `SolvedFieldCPConvergenceStatement`, `UniformFlowCPBoundStatement`),
the regular core also on `LimitRowGlueMapsCoreTendstoStatement E`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The three differences -/

/-- **The two transported correspondences agree**: both are heterogeneously equal to `C`. -/
theorem SplitStaticRows.pkbCorrespondence_eq_rowSlabCorrespondenceToLimitRow
    [NeZero (Module.finrank ℝ E)] {k : ℕ} {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E}
    {δ : ℕ → ℝ} {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} (hrows : SplitStaticRows k A X δ y)
    (htime : ∀ i, (X i).time = 0) {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (rowSlabFamily X hrows.hasRegularKernelSlab φ R o).flow) (Iic (0 : ℝ))) :
    hrows.pkbCorrespondence htime C = hrows.rowSlabCorrespondenceToLimitRow htime C :=
  eq_of_heq ((hrows.pkbCorrespondence_heq htime C).trans
    (hrows.rowSlabCorrespondenceToLimitRow_heq htime C).symm)

/-- **The slice `ℛ_{-a}` lies in `ℛ*`** for a window `(b, 0) ∋ -a`, by the isolated `ℛ ⊆ ℛ*`
step with the proved `limitRowRegularStar`. -/
theorem sliceInclusionGen_mem_limitRowStar [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))}
    (hZ : IsLimitRowSlabLimit Z φ R C) {a b : ℝ} {M : ℕ}
    (hS : Setting (limitRowWindow Z φ R M b) (limitRowWindowCorrespondence Z φ R C M b)
      (∅ ∩ Ioo b 0) (bamlerHn (Module.finrank ℝ E)))
    (hI : ∀ o, (limitRowWindow Z φ R M b o).times.OrdConnected)
    (hIn : ∀ o, (limitRowWindow Z φ R M b o).times.Nontrivial)
    (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M b)) (hb : b < -a) (ha : 0 < a)
    (n : ℕ) (z : MetricFlow.SliceManifold R.flow (-a) n) :
    sliceInclusionGen R.flow (-a) n z ∈ limitRowStar Z φ R C M b hI hIn hcompat := by
  have hreg : sliceInclusionGen R.flow (-a) n z ∈ R.flow.regularPart :=
    (z : R.flow.regularPart).2
  have htw : ((sliceInclusionGen R.flow (-a) n z).time : ℝ) = -a :=
    MetricFlow.SliceManifold.time_val z
  exact regularPart_subset_limitRowStar_of_regularStar (limitRowRegularStar E) hlim hZ hS hI hIn
    hcompat hreg (by rw [htw]; exact ⟨hb, by linarith⟩)

/-- **The limit potentials agree at `n = 4`.** -/
theorem rowSliceGlueLimitPotentialGen_four (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (hR : R.times = Iic 0) (a : ℝ) :
    rowSliceGlueLimitPotentialGen R hR a 4 = rowSliceGlueLimitPotential R hR a := by
  funext z
  change -Real.log ((4 * Real.pi * a) ^ (((4 : ℕ) : ℝ) / 2) *
      limitRowStarDensity R hR (sliceManifoldInclusion R.flow (-a) 4 z)) =
    -Real.log ((4 * Real.pi * a) ^ 2 *
      limitRowStarDensity R hR (sliceManifoldInclusion R.flow (-a) 4 z))
  rw [show ((4 : ℕ) : ℝ) / 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-! ## The bridges -/

/-- **The `n = 4` metric regular-chart child from its dimension-`n` version.** -/
theorem rowSliceGlueMetricRegularChart_of_gen {k Δ : ℕ}
    (h : RowSliceGlueMetricRegularChartStatementGen.{u} E 4 k Δ) :
    RowSliceGlueMetricRegularChartStatement.{u} E k Δ := by
  intro hdim hWA A X δ y hrows htime hself φ hφ R hR hfc hRb hR0 C hCc hCs hconv t hage a ha
    hA b M hb hlt hS hI hIn hcompat κ hκ G
  have _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have heq := hrows.pkbCorrespondence_eq_rowSlabCorrespondenceToLimitRow htime C
  revert hS G
  rw [← heq]
  intro hS G
  have hZ := hrows.pkb_isLimitRowSlabLimit htime hφ hR hfc hRb hR0 hCc hCs hconv
  have hlim := hrows.pkb_limitRow_tolerance_tendsto htime
  have ha0 : 0 < a := by linarith [ha.1]
  exact h hdim (by norm_num) hWA A X δ y hrows htime hself φ hφ R hR hfc hRb hR0 C hCc hCs hconv
    t hage a ha hA b M hb hlt hS hI hIn hcompat κ hκ (G.toSpacetimeMapsAlong' hlim hZ hlt hS hκ)
    (sliceInclusionGen_mem_limitRowStar hlim hZ hS hI hIn hcompat hb ha0 4)

/-- **The `n = 4` potential regular-chart child from its dimension-`n` version.** -/
theorem rowSliceGluePotentialRegularChart_of_gen {k Δ : ℕ}
    (h : RowSliceGluePotentialRegularChartStatementGen.{u} E 4 k Δ) :
    RowSliceGluePotentialRegularChartStatement.{u} E k Δ := by
  intro hdim hWA A X δ y hrows htime hself φ hφ R hR hfc hRb hR0 C hCc hCs hconv t hage a ha
    hA b M hb hlt hS hI hIn hcompat κ hκ G
  have _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have heq := hrows.pkbCorrespondence_eq_rowSlabCorrespondenceToLimitRow htime C
  revert hS G
  rw [← heq]
  intro hS G φc ht hn c' hc'
  have hZ := hrows.pkb_isLimitRowSlabLimit htime hφ hR hfc hRb hR0 hCc hCs hconv
  have hlim := hrows.pkb_limitRow_tolerance_tendsto htime
  have ha0 : 0 < a := by linarith [ha.1]
  have h' := h hdim (by norm_num) hWA A X δ y hrows htime hself φ hφ R hR hfc hRb hR0 C hCc hCs
    hconv t hage a ha hA b M hb hlt hS hI hIn hcompat κ hκ
    (G.toSpacetimeMapsAlong' hlim hZ hlt hS hκ)
    (sliceInclusionGen_mem_limitRowStar hlim hZ hS hI hIn hcompat hb ha0 4) φc ht hn c' hc'
  rwa [rowSliceGlueLimitPotentialGen_four] at h'

/-- **The `n = 4` test convergence child from its dimension-`n` version.** -/
theorem rowSliceGluePotentialTests_of_gen {k Δ : ℕ}
    (h : RowSliceGluePotentialTestsStatementGen.{u} E 4 k Δ) :
    RowSliceGluePotentialTestsStatement.{u} E k Δ := by
  intro hdim hWA A X δ y hrows htime hself φ hφ R hR hfc hRb hR0 C hCc hCs hconv t hage a ha
    hA b M hb hlt hS hI hIn hcompat κ hκ G
  have _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have heq := hrows.pkbCorrespondence_eq_rowSlabCorrespondenceToLimitRow htime C
  revert hS G
  rw [← heq]
  intro hS G
  have hZ := hrows.pkb_isLimitRowSlabLimit htime hφ hR hfc hRb hR0 hCc hCs hconv
  have hlim := hrows.pkb_limitRow_tolerance_tendsto htime
  have ha0 : 0 < a := by linarith [ha.1]
  exact h hdim (by norm_num) hWA A X δ y hrows htime hself φ hφ R hR hfc hRb hR0 C hCc hCs hconv
    t hage a ha hA b M hb hlt hS hI hIn hcompat κ hκ (G.toSpacetimeMapsAlong' hlim hZ hlt hS hκ)
    (sliceInclusionGen_mem_limitRowStar hlim hZ hS hI hIn hcompat hb ha0 4)

/-! ## Closures -/

/-- **The `n = 4` metric regular-chart child, proved** (the Ricci bounds and the `L²` decay are
proved). -/
theorem rowSliceGlueMetricRegularChart {k Δ : ℕ} :
    RowSliceGlueMetricRegularChartStatement.{u} E k Δ :=
  rowSliceGlueMetricRegularChart_of_gen
    (rowSliceGlueMetricRegularChartGen_of_fixedTime
      (rowSliceGlueMetricFixedTimeGen_of_timeVariation
        (rowSliceGlueMetricTimeVariationGen_of_ricciDecay
          (rowSliceGlueRicciDecayGen_of_children rowSliceGlueRicciBounds
            rowSliceGlueRicciL2Decay))))

/-- **The `n = 4` potential regular-chart child over the slice transitions.** -/
theorem rowSliceGluePotentialRegularChart_of_sliceTransition {k Δ : ℕ}
    (hST : RowSliceGlueSliceTransitionStatementGen.{u} E 4 k Δ) :
    RowSliceGluePotentialRegularChartStatement.{u} E k Δ :=
  rowSliceGluePotentialRegularChart_of_gen
    (rowSliceGluePotentialRegularChartGen_of_sliceTransition hST)

/-- **The `n = 4` test convergence child over the slice transitions.** -/
theorem rowSliceGluePotentialTests_of_sliceTransition {k Δ : ℕ}
    (hST : RowSliceGlueSliceTransitionStatementGen.{u} E 4 k Δ) :
    RowSliceGluePotentialTestsStatement.{u} E k Δ :=
  rowSliceGluePotentialTests_of_gen
    (rowSliceGluePotentialTestsGen_of_leaves hST rowSliceGlueRicciBounds rowSliceGlueRicciL2Decay)

/-- **The `n = 4` potential regular-chart child over the two generic `C^p` children.** -/
theorem rowSliceGluePotentialRegularChart_of_cpChildren {k Δ : ℕ}
    (hS : RicciFlow.Analysis.Calculus.SolvedFieldCPConvergenceStatement.{0})
    (hF : RicciFlow.Analysis.ODE.UniformFlowCPBoundStatement.{0}) :
    RowSliceGluePotentialRegularChartStatement.{u} E k Δ :=
  rowSliceGluePotentialRegularChart_of_sliceTransition
    (rowSliceGlueSliceTransitionGen_of_children hS hF)

/-- **The `n = 4` test convergence child over the two generic `C^p` children.** -/
theorem rowSliceGluePotentialTests_of_cpChildren {k Δ : ℕ}
    (hS : RicciFlow.Analysis.Calculus.SolvedFieldCPConvergenceStatement.{0})
    (hF : RicciFlow.Analysis.ODE.UniformFlowCPBoundStatement.{0}) :
    RowSliceGluePotentialTestsStatement.{u} E k Δ :=
  rowSliceGluePotentialTests_of_sliceTransition (rowSliceGlueSliceTransitionGen_of_children hS hF)

/-- **Lane B's regular core over the gluing core with point convergence and the slice
transitions.** -/
theorem rowSliceRegularCore_of_coreTendsto_sliceTransition {k Δ : ℕ}
    (h1 : LimitRowGlueMapsCoreTendstoStatement.{u} E)
    (hST : RowSliceGlueSliceTransitionStatementGen.{u} E 4 k Δ) :
    RowSliceRegularCoreStatement.{u} E k Δ :=
  rowSliceRegularCore_of_tendsto_chartChildren h1 rowSliceGlueMetricRegularChart
    (rowSliceGluePotentialRegularChart_of_sliceTransition hST)
    (rowSliceGluePotentialTests_of_sliceTransition hST)

/-- **Lane B's regular core over the gluing core with point convergence and the two generic
`C^p` children.** -/
theorem rowSliceRegularCore_of_coreTendsto_cpChildren {k Δ : ℕ}
    (h1 : LimitRowGlueMapsCoreTendstoStatement.{u} E)
    (hS : RicciFlow.Analysis.Calculus.SolvedFieldCPConvergenceStatement.{0})
    (hF : RicciFlow.Analysis.ODE.UniformFlowCPBoundStatement.{0}) :
    RowSliceRegularCoreStatement.{u} E k Δ :=
  rowSliceRegularCore_of_coreTendsto_sliceTransition h1
    (rowSliceGlueSliceTransitionGen_of_children hS hF)

end RicciFlow.Bamler.Structure
