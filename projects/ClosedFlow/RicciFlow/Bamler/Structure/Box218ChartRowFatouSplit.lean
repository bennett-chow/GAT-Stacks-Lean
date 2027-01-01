/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box218LimitPerelmanDefectSplit

/-! # Box 2.18, child (A1-fatou): the chart Fatou passage, split

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Theorem 2.18 (l.746–772), first identity of
(2.19), via Theorem 15.69 (`Thm_limit_from_selfsimilar`, l.5581), proof second paragraph
(l.5607–5614); the passage of the row windows to the limit uses Bamler II (arXiv:2008.09298v2,
`synthflow31-arxiv-2.tex`) Theorem 9.31 (`Thm_smooth_convergence`, l.5430–5445).

`Box218ChartRowFatouStatement` (`Box218LimitPerelmanDefectSplit.lean:159`, frozen) is closed here
(`box218ChartRowFatou_of_children`) over two children, stated with the time-slice integrands of
the two windows (`box218ChartSliceDefect`, `box218RowSliceDefect`; the windows are their
`∫⁻ t in Ioo (-c) (-b)` by definition):

* (F-a) `Box218ChartRowPullbackStatement`: on each chart slice `s`, a family `Hᵢ` of
  `vol_{g_s}`-a.e.-measurable functions on the chart manifold whose `liminf` dominates the chart
  slice integrand a.e. and whose integrals are eventually at most the row slice integrals. This
  is the comparison family `Hᵢ = 1_{Uᵢ} · (row integrand ∘ ψᵢ) · (vᵢ ∘ ψᵢ) · Jac(ψᵢ)` of Theorem
  9.31; it closes the slice Fatou inequality `box218ChartRowSliceFatou_of_pullback`.
* (F-m) `Box218RowSliceDefectMeasurableStatement`: the row slice integrand is a.e.-measurable in
  time on every window (needed for Fatou in time).

The generic Fatou step (F-b) `lintegral_le_liminf_of_ae_le_liminf` is used twice: on the chart
slice, then in time (a chart time outside `φ.times` contributes `0`).

*Models checked.* Gaussian limit: the chart integrand vanishes, `Hᵢ = 0` works. Static flat torus
rows: the row slice integrand `n/(2|t|)` is continuous in `t`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology DifferentialGeometry Metric
open RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry
open scoped Manifold ContDiff NNReal ENNReal

attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf

namespace RicciFlow.Bamler.Structure

/-! ## (F-b) The generic Fatou step -/

/-- **Fatou with a comparison family.** If `A ≤ liminf Gᵢ` a.e., the `Gᵢ` are a.e.-measurable
and `∫ Gᵢ ≤ Bᵢ` eventually, then `∫ A ≤ liminf Bᵢ`. -/
theorem lintegral_le_liminf_of_ae_le_liminf {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A : α → ℝ≥0∞} {G : ℕ → α → ℝ≥0∞} {B : ℕ → ℝ≥0∞} (hG : ∀ i, AEMeasurable (G i) μ)
    (hA : ∀ᵐ x ∂μ, A x ≤ liminf (fun i => G i x) atTop)
    (hB : ∀ᶠ i in atTop, ∫⁻ x, G i x ∂μ ≤ B i) :
    ∫⁻ x, A x ∂μ ≤ liminf B atTop :=
  calc ∫⁻ x, A x ∂μ ≤ ∫⁻ x, liminf (fun i => G i x) atTop ∂μ := lintegral_mono_ae hA
    _ ≤ liminf (fun i => ∫⁻ x, G i x ∂μ) atTop := lintegral_liminf_le' hG
    _ ≤ liminf B atTop := liminf_le_liminf hB

/-! ## The slice integrands -/

section Slice

variable {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}

open scoped Classical in
/-- **The row slice integrand** at time `t`: `∫ 2|t| |Ric + ∇²fᵢ - g/(2|t|)|² dμ_{i,t}`, `0` unless
`t ∈ (-T_i, 0)`; the integrand of `box218RowDefectWindow`. -/
def box218RowSliceDefect (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (i : ℕ) (t : ℝ) : ℝ≥0∞ :=
  if ht : t ∈ limitTimes (L.toSmoothSeq.T i) then
    ∫⁻ p : (L.toSmoothSeq.rowFlow i).Slice ⟨t, ht⟩,
        ENNReal.ofReal (2 * |t|) * box218RowSolitonDefect L i t p
      ∂((L.toSmoothSeq.μ i).probability ⟨t, ht⟩ : Measure _)
  else 0

/-- **The chart slice integrand** at chart time `s`:
`∫ 2|s| |Ric + ∇²f - g/(2|s|)|²_{g_s} v dg_s` over the chart manifold. -/
def box218ChartSliceIntegrand (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (φ : SpacetimeChart L.limit.times L.flow.regularPart L.regSpacetime.time) (s : φ.times)
    (p : φ.Carrier) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * |(s : ℝ)|) * box218ChartSolitonDefect L φ s p *
    ENNReal.ofReal (box218FlowDensity L (φ (p, s)).val)

open scoped Classical in
/-- **The chart slice integral** at time `t`, `0` unless `t ∈ φ.times`; the integrand of
`box218ChartDefectWindow`. -/
def box218ChartSliceDefect (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (φ : SpacetimeChart L.limit.times L.flow.regularPart L.regSpacetime.time) (t : ℝ) : ℝ≥0∞ :=
  if ht : t ∈ φ.times then
    ∫⁻ p, box218ChartSliceIntegrand L φ ⟨t, ht⟩ p
      ∂(riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t))
  else 0

theorem box218RowDefectWindow_eq_lintegral (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (i : ℕ)
    (b c : ℝ) :
    box218RowDefectWindow L i b c = ∫⁻ t in Ioo (-c) (-b), box218RowSliceDefect L i t :=
  rfl

theorem box218ChartDefectWindow_eq_lintegral (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (φ : SpacetimeChart L.limit.times L.flow.regularPart L.regSpacetime.time) (b c : ℝ) :
    box218ChartDefectWindow L φ b c = ∫⁻ t in Ioo (-c) (-b), box218ChartSliceDefect L φ t :=
  rfl

end Slice

/-! ## Children -/

/-- **Child (F-a): the pull-back comparison family on a chart slice.** For a regular chart `φ` and
a chart time `s`, there are `vol_{g_s}`-a.e.-measurable `Hᵢ ≥ 0` on the chart manifold with
`chart integrand ≤ liminf Hᵢ` a.e. and `∫ Hᵢ dg_s ≤` the row slice integral at `s`, eventually.
*Source:* Bamler II (arXiv:2008.09298v2, `synthflow31-arxiv-2.tex`) Theorem 9.31
(`Thm_smooth_convergence`, l.5430–5445, (a)): an exhaustion `U_k` of `ℛ*` and time-preserving
diffeomorphisms `ψ_k : U_k → V_k ⊂ M_k × (-T_k, 0)` with `ψ_k^* g_k → g` and `v_k ∘ ψ_k → v` in
`C^{[ε_k⁻¹]}(U_k)`; `ℛ ⊂ ℛ*` from the proved `canonicalSplittingRegularity_one` (CSR(n,1)).
*Why true:* take `Hᵢ = 1_{Uᵢ} · 2|s| · |Ric + ∇²fᵢ - g/(2|s|)|² ∘ ψᵢ · (vᵢ ∘ ψᵢ) · Jᵢ` on the chart
slice (through `φ(·, s)`), `Jᵢ = dvol(ψᵢ^* gᵢ)/dvol(g_s)`, `0` off `Uᵢ`. Every point lies in `Uᵢ`
eventually; there `v > 0`, so `fᵢ ∘ ψᵢ → f` in `C²` and `Hᵢ →` the chart integrand (so even
pointwise everywhere). By change of variables `∫ Hᵢ dg_s = ∫_{ψᵢ(Uᵢ ∩ φ-slice)} … dμ_{i,s}`, at
most the full row slice integral (`s ∈ (-T_i, 0)` eventually, as `T_i → T_∞`).
*Dimension:* `SpacetimeChart.dim` is not pinned to `n` by the atlas; `φ.dim = n` on a nonempty
chart comes from the diffeomorphisms `ψᵢ` (a `0`-dimensional chart has zero integrand).
*Model:* Gaussian: chart integrand `0`, `Hᵢ = 0`.
*Size:* 300–400 lines (split next: (F-a1) Theorem 9.31 read on the chart slice, a named Bamler II
input; (F-a2) pointwise convergence of the defect under `C²` convergence of `g`, `f`; (F-a3)
change of variables and restriction; (F-c) `ℛ ⊂ ℛ*` via CSR(n,1)). -/
def Box218ChartRowPullbackStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf),
    ∀ φ ∈ L.regSpacetime.atlas, ∀ s : φ.times,
      ∃ H : ℕ → φ.Carrier → ℝ≥0∞,
        (∀ i, AEMeasurable (H i) (riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric s))) ∧
        (∀ᵐ p ∂(riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric s)),
          box218ChartSliceIntegrand L φ s p ≤ liminf (fun i => H i p) atTop) ∧
        ∀ᶠ i in atTop,
          ∫⁻ p, H i p ∂(riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric s)) ≤
            box218RowSliceDefect L i s

/-- **Child (F-m): the row slice integrand is measurable in time.** For `0 < b < c`, the row slice
integrand is a.e.-measurable for Lebesgue measure on `(-c, -b)`.
*Why true:* off `(-T_i, 0)` it is `0`. On the compact row `M_i × (-T_i, 0)` the metric, the heat
kernel `K_i` and the density `vᵢ(·, t) = ∫ K_i(y, t/2; ·, t) dμ_{i,t/2}(y) > 0` are smooth, so
`fᵢ` and the Hilbert–Schmidt defect are continuous on `M_i × (-T_i, 0)`, and
`t ↦ ∫ 2|t| |…|² vᵢ dg_{i,t}` is continuous on `(-T_i, 0)` (compact `M_i`, dominated
convergence); a function continuous on an open set and `0` off it is measurable.
*Model:* static flat torus: `n/(2|t|)` on `(-T_i, 0)`.
*Size:* 150–250 lines (joint continuity of the reproduction density; the slice measures as
densities against a fixed volume). -/
def Box218RowSliceDefectMeasurableStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (i : ℕ) (b c : ℝ), 0 < b → b < c →
      AEMeasurable (box218RowSliceDefect L i) (volume.restrict (Ioo (-c) (-b)))

/-! ## The glue -/

/-- **The slice Fatou inequality** from (F-a): on every chart slice, the chart slice integral is at
most the `liminf` of the row slice integrals. -/
theorem box218ChartRowSliceFatou_of_pullback (hF : Box218ChartRowPullbackStatement)
    {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (φ : SpacetimeChart L.limit.times L.flow.regularPart L.regSpacetime.time)
    (hφ : φ ∈ L.regSpacetime.atlas) (t : ℝ) :
    box218ChartSliceDefect L φ t ≤ liminf (fun i => box218RowSliceDefect L i t) atTop := by
  by_cases ht : t ∈ φ.times
  · obtain ⟨H, hHm, hHle, hHint⟩ := hF L φ hφ ⟨t, ht⟩
    rw [box218ChartSliceDefect, dite_eq_left ht]
    exact lintegral_le_liminf_of_ae_le_liminf hHm hHle hHint
  · rw [box218ChartSliceDefect, dite_eq_right ht]
    exact bot_le

/-- **(A1-fatou) `Box218ChartRowFatouStatement`** over (F-a) and (F-m): slice Fatou, then Fatou in
time. -/
theorem box218ChartRowFatou_of_children (hF : Box218ChartRowPullbackStatement)
    (hM : Box218RowSliceDefectMeasurableStatement) : Box218ChartRowFatouStatement := by
  intro n _ Y₀ τ₀ Tinf L φ hφ b c hb hbc _
  rw [box218ChartDefectWindow_eq_lintegral]
  simp_rw [box218RowDefectWindow_eq_lintegral]
  exact lintegral_le_liminf_of_ae_le_liminf (fun i => hM L i b c hb hbc)
    (Eventually.of_forall fun t => box218ChartRowSliceFatou_of_pullback hF L φ hφ t)
    (Eventually.of_forall fun i => le_rfl)

/-- **(Ae-1)** over (A1-row-W), (A1-lim), (F-a) and (F-m). -/
theorem box218LimitPerelmanDefectBound_of_fatouLeaves (hW : Box218RowWEntropyStatement)
    (hN : Box218RowNashTendstoStatement) (hF : Box218ChartRowPullbackStatement)
    (hM : Box218RowSliceDefectMeasurableStatement) :
    Box218LimitPerelmanDefectBoundStatement :=
  box218LimitPerelmanDefectBound_of_leaves hW hN (box218ChartRowFatou_of_children hF hM)

end RicciFlow.Bamler.Structure
