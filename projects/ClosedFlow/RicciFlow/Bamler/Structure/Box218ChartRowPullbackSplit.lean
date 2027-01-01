/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box218ChartRowFatouSplit

/-! # Box 2.18, child (F-a): the pull-back comparison family on a chart slice, split

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Theorem 2.18 (l.746–772), via Theorem 15.69
(`Thm_limit_from_selfsimilar`, l.5581), proof second paragraph (l.5607–5614); Bamler II
(arXiv:2008.09298v2, `synthflow31-arxiv-2.tex`) Theorem 9.31 (`Thm_smooth_convergence`,
l.5430–5445, (a)).

`Box218ChartRowPullbackStatement` (`Box218ChartRowFatouSplit.lean:128`, frozen) is closed here
(`box218ChartRowPullback_of_thm931`) over two named children:

* (F-a1) `Box218ChartSliceThm931Statement`, the named Bamler II input: on a chart slice, maps
  `ψᵢ` from the chart manifold into the rows and weights `wᵢ = 1_{Uᵢ} · (vᵢ ∘ ψᵢ) · Jᵢ` with
  (a) measurability, (b) `wᵢ → v` pointwise, (c) the row defect along `ψᵢ` converges to the
  chart defect (this is (F-a2): the defect is a continuous function of the `2`-jet of `(g, f)` at
  a point where `v > 0`, and Theorem 9.31 gives `C^∞` convergence of `ψᵢ^* gᵢ` and `vᵢ ∘ ψᵢ`),
  (d) the push-forward of `wᵢ dg_s` under `ψᵢ` is at most `μ_{i,s}` (this is (F-a3): change of
  variables with Jacobian `Jᵢ`, `μ_{i,s} = vᵢ dg_{i,s}`, and restriction to `ψᵢ(Uᵢ)`).
  `ℛ ⊂ ℛ*` (F-c) enters through Theorem 9.31 being applied on a chart of `ℛ`.
* (F-r) `Box218RowSolitonDefectMeasurableStatement`: the row defect is measurable on `M_i`.

The proved generic parts: the change of variables inequality for a push-forward bound
(`lintegral_comp_mul_le_of_map_withDensity_le`) and the `liminf` of a product of convergent
sequences (`ENNReal.mul_le_liminf_mul_of_tendsto`).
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

/-! ## Generic parts -/

/-- **Change of variables, inequality form.** If the push-forward of `w dν` under `ψ` is at most
`μ`, then `∫ F(ψ x) w(x) dν(x) ≤ ∫ F dμ`. -/
theorem lintegral_comp_mul_le_of_map_withDensity_le {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {ν : Measure α} {μ : Measure β} {ψ : α → β} {w : α → ℝ≥0∞}
    {F : β → ℝ≥0∞} (hψ : Measurable ψ) (hw : Measurable w) (hF : Measurable F)
    (hle : (ν.withDensity w).map ψ ≤ μ) :
    ∫⁻ x, F (ψ x) * w x ∂ν ≤ ∫⁻ y, F y ∂μ :=
  calc ∫⁻ x, F (ψ x) * w x ∂ν = ∫⁻ x, F (ψ x) ∂(ν.withDensity w) := by
        have h := lintegral_withDensity_eq_lintegral_mul ν hw (hF.comp hψ)
        simp only [Pi.mul_apply, Function.comp_apply] at h
        rw [h]
        exact lintegral_congr fun x => mul_comm _ _
    _ = ∫⁻ y, F y ∂((ν.withDensity w).map ψ) := (lintegral_map hF hψ).symm
    _ ≤ ∫⁻ y, F y ∂μ := lintegral_mono' hle le_rfl

/-- **`liminf` of a product.** If `aᵢ → A` and `bᵢ → B ≠ ∞` in `ℝ≥0∞`, then
`A B ≤ liminf aᵢ bᵢ`. -/
theorem ENNReal.mul_le_liminf_mul_of_tendsto {a b : ℕ → ℝ≥0∞} {A B : ℝ≥0∞}
    (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 B)) (hB : B ≠ ⊤) :
    A * B ≤ liminf (fun i => a i * b i) atTop := by
  rcases eq_or_ne B 0 with h0 | h0
  · rw [h0, mul_zero]
    exact bot_le
  · exact ((ENNReal.Tendsto.mul ha (Or.inr hB) hb (Or.inl h0)).liminf_eq).ge

/-! ## Children -/

/-- **Child (F-a1): Bamler II Theorem 9.31 read on a chart slice (named Bamler II input).**
For a regular chart `φ` and a chart time `s`, there are maps `ψᵢ : φ-chart manifold → M_i` and
weights `wᵢ ≥ 0` on the chart manifold with
(a) `wᵢ` measurable, and `ψᵢ` measurable into the row slice at `s` whenever `s ∈ (-T_i, 0)`;
(b) `wᵢ(p) → v(φ(p, s))` for every `p`;
(c) `|Ric + ∇²fᵢ - g/(2|s|)|²_{g_{i,s}}(ψᵢ p) → |Ric + ∇²f - g/(2|s|)|²_{g_s}(p)` for every `p`;
(d) eventually (once `s ∈ (-T_i, 0)`), `ψᵢ_*(wᵢ dg_s) ≤ μ_{i,s}`.
*Source:* Bamler II (arXiv:2008.09298v2, `synthflow31-arxiv-2.tex`) Theorem 9.31
(`Thm_smooth_convergence`, l.5430–5445, (a)): an exhaustion `U_k` of `ℛ*` and time-preserving
diffeomorphisms `ψ_k : U_k → V_k ⊂ M_k × (-T_k, 0)` with `ψ_k^* g_k → g`, `v_k ∘ ψ_k → v` in
`C^{[ε_k⁻¹]}(U_k)`, along the whole sequence (`L.converges` is along the whole sequence);
`ℛ ⊂ ℛ*` (F-c).
*Why true:* take `ψᵢ = ψ_i(·, s) ∘ φ(·, s)` on `Uᵢ ∩ φ-slice` (extended by a constant off it,
measurable since `Uᵢ` is open) and `wᵢ = 1_{Uᵢ} · (vᵢ ∘ ψᵢ) · Jᵢ`, `Jᵢ = dvol(ψᵢ^* gᵢ)/dvol(g_s)`.
(b): every `p` lies in `Uᵢ` eventually, `vᵢ ∘ ψᵢ → v` and `Jᵢ → 1` (`C⁰` convergence of the
metrics). (c) (F-a2): at `p`, `v > 0`, so `fᵢ ∘ ψᵢ → f` in `C²` near `p`, and the Hilbert–Schmidt
defect is a continuous function of the `2`-jet of `(g, f)` (chart Hessian formula
`hessFun_tangentCoordChange_eq_sum`, Ricci in coordinates); it is invariant under the isometry
`ψᵢ : (Uᵢ, ψᵢ^* gᵢ) → (M_i, g_{i,s})`. (d) (F-a3): `ψᵢ` is injective on `Uᵢ` with Jacobian `Jᵢ`,
so `ψᵢ_*(1_{Uᵢ} Jᵢ dg_s) = dg_{i,s}|_{ψᵢ(Uᵢ)}`, and `μ_{i,s} = vᵢ dg_{i,s}`.
*Model:* Gaussian: any `ψᵢ`, `wᵢ` from the Euclidean charts; both defects `0`.
*Size:* (b), (c) 150–250 lines over a `C²` chart convergence notion; (d) 100–150 lines. -/
def Box218ChartSliceThm931Statement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf),
    ∀ φ ∈ L.regSpacetime.atlas, ∀ s : φ.times,
      ∃ (ψ : ∀ i, φ.Carrier → L.toSmoothSeq.M i) (w : ℕ → φ.Carrier → ℝ≥0∞),
        (∀ i, Measurable (w i)) ∧
        (∀ i (hs : (s : ℝ) ∈ limitTimes (L.toSmoothSeq.T i)),
          Measurable (β := (L.toSmoothSeq.rowFlow i).Slice ⟨s, hs⟩) (ψ i)) ∧
        (∀ p, Tendsto (fun i => w i p) atTop
          (𝓝 (ENNReal.ofReal (box218FlowDensity L (φ (p, s)).val)))) ∧
        (∀ p, Tendsto (fun i => box218RowSolitonDefect L i s (ψ i p)) atTop
          (𝓝 (box218ChartSolitonDefect L φ s p))) ∧
        ∀ᶠ i in atTop, ∀ hs : (s : ℝ) ∈ limitTimes (L.toSmoothSeq.T i),
          Measure.map (β := (L.toSmoothSeq.rowFlow i).Slice ⟨s, hs⟩) (ψ i)
              ((riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric s)).withDensity (w i)) ≤
            ((L.toSmoothSeq.μ i).probability ⟨s, hs⟩ : Measure _)

/-- **Child (F-r): the row defect is measurable on the row slices.** For each row `i` and time
`t ∈ (-T_i, 0)`, `p ↦ |Ric + ∇²fᵢ - g/(2|t|)|²_{g_{i,t}}(p)` is measurable on the slice.
*Why true:* for `t, t/2 ∈ (-T_i, 0)` the potential `fᵢ(·, t)` is smooth (positive smooth
reproduction density on the compact `M_i`), otherwise it is `0`; so the frame sums are continuous
on the orthonormal frame bundle, and the supremum over the compact fibre is continuous in `p`
(equivalently, the frame-independent Hilbert–Schmidt norm `|B|²_g` of a continuous symmetric
tensor); the slice topology is the manifold topology. *Size:* 60–120 lines. -/
def Box218RowSolitonDefectMeasurableStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (i : ℕ) (t : ℝ) (ht : t ∈ limitTimes (L.toSmoothSeq.T i)),
      Measurable fun p : (L.toSmoothSeq.rowFlow i).Slice ⟨t, ht⟩ => box218RowSolitonDefect L i t p

/-! ## The glue -/

open scoped Classical in
/-- **(F-a) `Box218ChartRowPullbackStatement`** over the named Bamler II input (F-a1) and the
measurability of the row defect (F-r): `Hᵢ = 2|s| · (row defect ∘ ψᵢ) · wᵢ` once
`s ∈ (-T_i, 0)`, `0` before. -/
theorem box218ChartRowPullback_of_thm931 (h931 : Box218ChartSliceThm931Statement)
    (hR : Box218RowSolitonDefectMeasurableStatement) : Box218ChartRowPullbackStatement := by
  intro n _ Y₀ τ₀ Tinf L φ hφ s
  obtain ⟨ψ, w, hw, hψ, hwlim, hdef, hmap⟩ := h931 L φ hφ s
  have hsL : (s : ℝ) ∈ limitTimes Tinf := L.limit.subset (φ.times_subset s.2)
  have hT : ∀ᶠ i in atTop, (s : ℝ) ∈ limitTimes (L.toSmoothSeq.T i) :=
    (L.T_tendsto.eventually (lt_mem_nhds hsL.2)).mono fun _ hi => ⟨hsL.1, hi⟩
  refine ⟨fun i p => if hs : (s : ℝ) ∈ limitTimes (L.toSmoothSeq.T i) then
      ENNReal.ofReal (2 * |(s : ℝ)|) * box218RowSolitonDefect L i s (ψ i p) * w i p else 0,
    fun i => ?_, Eventually.of_forall fun p => ?_, ?_⟩
  · by_cases hs : (s : ℝ) ∈ limitTimes (L.toSmoothSeq.T i)
    · simp only [dite_eq_left hs]
      exact ((((hR L i s hs).comp (hψ i hs)).const_mul _).mul (hw i)).aemeasurable
    · simp only [dite_eq_right hs]
      exact aemeasurable_const
  · rw [box218ChartSliceIntegrand]
    have hcongr : (fun i => if hs : (s : ℝ) ∈ limitTimes (L.toSmoothSeq.T i) then
        ENNReal.ofReal (2 * |(s : ℝ)|) * box218RowSolitonDefect L i s (ψ i p) * w i p else 0)
          =ᶠ[atTop] fun i =>
            ENNReal.ofReal (2 * |(s : ℝ)|) * box218RowSolitonDefect L i s (ψ i p) * w i p :=
      hT.mono fun i hs => dite_eq_left hs
    rw [liminf_congr hcongr]
    exact ENNReal.mul_le_liminf_mul_of_tendsto (ENNReal.Tendsto.const_mul (hdef p)
      (Or.inr ENNReal.ofReal_ne_top)) (hwlim p) ENNReal.ofReal_ne_top
  · filter_upwards [hT, hmap] with i hs hmi
    rw [box218RowSliceDefect, dite_eq_left hs]
    simp only [dite_eq_left hs]
    exact lintegral_comp_mul_le_of_map_withDensity_le
      (β := (L.toSmoothSeq.rowFlow i).Slice ⟨s, hs⟩) (hψ i hs) (hw i)
      ((hR L i s hs).const_mul _) (hmi hs)

end RicciFlow.Bamler.Structure
