/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueLocal
import RicciFlow.Bamler.Structure.Thm1560WorldlineWiring

/-! # The two-point kernel child of the local atlas over two children

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31,
lines 5430–5455; journal Theorem 9.21(b)), locally uniform, in atlas form.

`limitRowGlueLocalKernel_of_children` proves `LimitRowGlueLocalKernelStatement E` from

* `ConvergenceChartKernelPairUniformStatement`: Theorem 9.21(b) for two atlas members in the
  abstract setting of Section 9.4 (`Setting`), uniformly on compact sets of pairs of points of the
  two limit-chart images with `t(y) < t(x)`; this is the locally uniform form of F0's pointwise
  `HeatKernelPairTendsto` (`ConvergenceChart.heatKernelPairTendsto_all`);
* `LimitRowStageKernelStatement`: on the window of a limit row, the heat kernel of the regular
  part is the row kernel `K(x, T + t; y, T + s)` (journal Theorem 9.12(f) for a smooth flow,
  `regularPartHeatKernel_evolvingMetricFlowOfSuperRicciFlowOn`, read through the slab shift, the
  support restriction and the window restriction).

*The adapter* (proved here). The compact set `L` of pairs of points of `R` is moved to the
window limit by the homeomorphism `restrictSpaceTimeHomeomorph` (as in `isOpen_lrglDom`); the
local maps are read through `lrglMap_eq` at the chart preimages; the stage kernel is the row
kernel by the second child; the window limit kernel is that of `R` by
`regularPartHeatKernel_restrict_eq`.

*Why the children are true.* The first: by contradiction and compactness one has pairs
`(x_j, y_j) → (x, y)` in the compact set along stages `n_j`; the stage points `ψ_{n_j}(x_j)`
converge to `x` within the correspondence (field (c), `convergesIff_self`, convergent chart
coordinates; the chart maps are open embeddings), so Theorem 9.21(e) of the second member
(`ConvergenceChart.heatKernel_tendsto`, locally uniform in `y`) gives
`K^{n_j}(ψ x_j; ψ y_j) → K^∞(x; y)`, and the joint continuity of `K^∞` on the regular part
(`contMDiffOn_regularPartHeatKernel_chartProd`) gives `K^∞(x_j; y_j) → K^∞(x; y)`. The second:
the window of a row is a smooth closed Ricci flow on an open time interval, every point is
regular, and the conjugate heat kernel measures are `K(x, T + t; ·, T + s) dg_{T+s}`, so the
continuous chart densities agree with the row kernel.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Topology
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u v uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The children -/

/-- **Child (Theorem 9.21(b), locally uniform).** In the setting of Section 9.4, for two atlas
members `Kα`, `Kβ` and a compact set `L` of pairs `(x, y)` with `x` in the image of `Kα.lim`, `y`
in the image of `Kβ.lim` and `t(y) < t(x)`, the stage kernels at `(ψ^α_n x, ψ^β_n y)` converge to
`K^∞(x; y)` uniformly on `L`. -/
def ConvergenceChartKernelPairUniformStatement : Prop :=
  ∀ {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
    {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0},
    Setting P C J H → ∀ Kα Kβ : ConvergenceChart P C J,
    ∀ L : Set ((P none).flow.SpaceTime × (P none).flow.SpaceTime), IsCompact L →
      (∀ z ∈ L, z.1 ∈ range Kα.lim.toSpaceTime ∧ z.2 ∈ range Kβ.lim.toSpaceTime ∧
        (z.2.time : ℝ) < z.1.time) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z ∈ L,
        ∀ (p : Kα.lim.Carrier × Kα.lim.times) (q : Kβ.lim.Carrier × Kβ.lim.times),
          Kα.lim.toSpaceTime p = z.1 → Kβ.lim.toSpaceTime q = z.2 →
          ∀ (hsn : (p.2 : ℝ) ∈ (Kα.chart n).times) (htn : (q.2 : ℝ) ∈ (Kβ.chart n).times),
            |(P (some n)).flow.regularPartHeatKernel
                ((Kα.chart n).toSpaceTime (Kα.toCarrier n p.1, ⟨p.2, hsn⟩))
                ((Kβ.chart n).toSpaceTime (Kβ.toCarrier n q.1, ⟨q.2, htn⟩)) -
              (P none).flow.regularPartHeatKernel z.1 z.2| < ε

variable (E) in
/-- **Child (the stage kernel is the row kernel).** On the window `Ioo a 0` of the slab of row
`φ (k + M)`, with the slab starting below `a`, the heat kernel of the regular part at
`(s, x)`, `(t, y)`, `t < s`, is the row kernel `K(x, T + s; y, T + t)`. -/
def LimitRowStageKernelStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ)
    (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (M : ℕ) (a : ℝ) (k : ℕ),
    (Z (φ (k + M))).shiftStart < a →
    ∀ (s t : ℝ) (hs : s ∈ (limitRowWindow Z φ R M a (some k)).times)
      (ht : t ∈ (limitRowWindow Z φ R M a (some k)).times)
      (x : (limitRowWindow Z φ R M a (some k)).flow.Slice ⟨s, hs⟩)
      (y : (limitRowWindow Z φ R M a (some k)).flow.Slice ⟨t, ht⟩), t < s →
      (limitRowWindow Z φ R M a (some k)).flow.regularPartHeatKernel ⟨⟨s, hs⟩, x⟩ ⟨⟨t, ht⟩, y⟩ =
        (Z (φ (k + M))).K x.val ((Z (φ (k + M))).T + s) y.val ((Z (φ (k + M))).T + t)

/-! ## The adapter -/

/-- **The two-point kernel child of the local atlas over its two children.** See the module
docstring. -/
theorem limitRowGlueLocalKernel_of_children
    (hA : ConvergenceChartKernelPairUniformStatement.{u, u})
    (hB : LimitRowStageKernelStatement.{u} E) :
    LimitRowGlueLocalKernelStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS τ hτ Kα Kβ L hL hLd ε hε
  have hS' := hS.comp_strictMono hτ
  have hR : R.times = Iic 0 := hZ.2.1
  have hmem : ∀ r : ℝ, r ≤ 0 → r ∈ R.times := fun r h => by rw [hR]; exact h
  set Jw : Set ℝ := (Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times with hJwdef
  have hJc : Jw.OrdConnected :=
    (ordConnected_Iic.inter ordConnected_Ioo).inter (by rw [hR]; exact ordConnected_Iic)
  have hJ : ∀ t : Jw, IsLeftAccumulationTime Jw t := by
    intro t
    have h1 : a < (t : ℝ) := t.2.1.2.1
    have h2 : (t : ℝ) < 0 := t.2.1.2.2
    refine isLeftAccumulationTime_of_ordConnected hJc t ⟨⟨(a + t) / 2, ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩, ?_⟩
    · exact show (a + t) / 2 ≤ 0 by linarith
    · linarith
    · linarith
    · exact hmem _ (by linarith)
    · exact show (a + t) / 2 < (t : ℝ) by linarith
  have hRI : R.times.OrdConnected := by rw [hR]; exact ordConnected_Iic
  have hRl : ∀ t ∈ R.times, ∃ s ∈ R.times, s < t := fun t ht =>
    ⟨t - 1, hmem _ (by rw [hR] at ht; simp only [mem_Iic] at ht; linarith), by linarith⟩
  have hopen : IsOpen (Subtype.val ⁻¹' Jw : Set R.times) := by
    have he : (Subtype.val ⁻¹' Jw : Set R.times) = Subtype.val ⁻¹' Ioo a 0 := by
      ext t
      exact ⟨fun h => h.1.2, fun h => ⟨⟨(show (t : ℝ) < 0 from h.2).le, h⟩, t.2⟩⟩
    rw [he]
    exact isOpen_Ioo.preimage continuous_subtype_val
  set e := R.flow.restrictSpaceTimeHomeomorph (inter_subset_right : Jw ⊆ R.times) hJ
  have hJmem : ∀ x : R.flow.SpaceTime, (x.time : ℝ) ∈ Ioo a 0 → (x.time : ℝ) ∈ Jw :=
    fun x h => ⟨⟨h.2.le, h⟩, x.time.2⟩
  set Ls : Set ({x : R.flow.SpaceTime // (x.time : ℝ) ∈ Jw} ×
      {x : R.flow.SpaceTime // (x.time : ℝ) ∈ Jw}) :=
    Prod.map Subtype.val Subtype.val ⁻¹' L with hLsdef
  have hLs : IsCompact Ls := by
    have hemb : Topology.IsEmbedding (Prod.map
        (Subtype.val : {x : R.flow.SpaceTime // (x.time : ℝ) ∈ Jw} → R.flow.SpaceTime)
        (Subtype.val : {x : R.flow.SpaceTime // (x.time : ℝ) ∈ Jw} → R.flow.SpaceTime)) :=
      Topology.IsEmbedding.subtypeVal.prodMap Topology.IsEmbedding.subtypeVal
    rw [hemb.isCompact_iff]
    convert hL using 1
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw
    · intro hz
      obtain ⟨⟨h1, -⟩, ⟨h2, -⟩, -⟩ := hLd z hz
      exact ⟨(⟨z.1, hJmem _ h1⟩, ⟨z.2, hJmem _ h2⟩), hz, rfl⟩
  set L' : Set ((limitRowWindow Z φ R M a none).flow.SpaceTime ×
      (limitRowWindow Z φ R M a none).flow.SpaceTime) := Prod.map e.symm e.symm '' Ls
    with hL'def
  have hL' : IsCompact L' := hLs.image (e.symm.continuous.prodMap e.symm.continuous)
  have hL'd : ∀ w ∈ L', w.1 ∈ range Kα.lim.toSpaceTime ∧ w.2 ∈ range Kβ.lim.toSpaceTime ∧
      (w.2.time : ℝ) < w.1.time := by
    rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
    obtain ⟨⟨h1, hx⟩, ⟨h2, hy⟩, ht⟩ := hLd _ hxy
    exact ⟨hx, hy, ht⟩
  have hev := hA hS' Kα Kβ L' hL' hL'd ε hε
  filter_upwards [hev, Kα.eventually_embedding, Kβ.eventually_embedding] with n hn hαn hβn
  intro z hz
  obtain ⟨hx, hy, hlt'⟩ := hLd z hz
  obtain ⟨qα, hqα⟩ := hx.choose_spec
  obtain ⟨qβ, hqβ⟩ := hy.choose_spec
  have hsn : (qα.2 : ℝ) ∈ (Kα.chart n).times := hαn.1 qα.2.2
  have htn : (qβ.2 : ℝ) ∈ (Kβ.chart n).times := hβn.1 qβ.2.2
  rw [lrglMap_eq Kα n hx qα hqα hsn, lrglMap_eq Kβ n hy qβ hqβ htn]
  have htα : (qα.2 : ℝ) = z.1.time := congrArg (fun w => (w.time : ℝ)) hqα
  have htβ : (qβ.2 : ℝ) = z.2.time := congrArg (fun w => (w.time : ℝ)) hqβ
  have hts : (qβ.2 : ℝ) < qα.2 := by rw [htα, htβ]; exact hlt'
  have hzL : (Prod.map e.symm e.symm (⟨z.1, hJmem _ hx.choose⟩, ⟨z.2, hJmem _ hy.choose⟩) :
      (limitRowWindow Z φ R M a none).flow.SpaceTime ×
        (limitRowWindow Z φ R M a none).flow.SpaceTime) ∈ L' := ⟨_, hz, rfl⟩
  have h := hn _ hzL qα qβ (by exact hqα) (by exact hqβ) hsn htn
  refine lt_of_eq_of_lt ?_ h
  congr 2
  · refine Eq.symm ((hB Y Z φ R M a (τ n) (hlt (τ n)) qα.2 qβ.2
      ((Kα.chart n).times_subset hsn) ((Kβ.chart n).times_subset htn)
      ((Kα.chart n).slice ⟨qα.2, hsn⟩ (Kα.toCarrier n qα.1))
      ((Kβ.chart n).slice ⟨qβ.2, htn⟩ (Kβ.toCarrier n qβ.1)) hts).trans ?_)
    congr 1
    all_goals first | rfl | (rw [htα]) | (rw [htβ])
  · exact (regularPartHeatKernel_restrict_eq (F := R.flow) (inter_subset_right : Jw ⊆ R.times)
      hRI hRl hJc hopen hJ (e.symm ⟨z.1, hJmem _ hx.choose⟩) (e.symm ⟨z.2, hJmem _ hy.choose⟩)).symm

end RicciFlow.Bamler.Structure
