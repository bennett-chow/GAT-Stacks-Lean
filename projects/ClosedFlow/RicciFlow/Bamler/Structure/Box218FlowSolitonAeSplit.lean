/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box218FlowSolitonPotentialSplit

/-! # Box 2.18, child (P1-b): the soliton identity a.e. from constant Nash entropy, split

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Theorem 2.18
(`Thm_metric_soliton_limit_main`, l.746–772), first identity of (2.19), proved (l.7651) by
Theorem 15.69 (`Thm_limit_from_selfsimilar`, l.5581), second case (constant `𝒩_{x_∞}` on
`(0, T_∞)`), proof second paragraph (l.5607–5614).

`Box218FlowSolitonAeStatement` (`Box218FlowSolitonPotentialSplit.lean:117`, frozen) is closed here
(`box218FlowSolitonAe_of_children`) over two children, both stated for the weighted squared
soliton defect `|Ric + ∇²f - g/(2|s|)|²_{g_s} v` on regular chart slices
(`box218ChartSolitonDefect`, Hilbert–Schmidt norm read through `g_s`-orthonormal frames):

* (Ae-1) `Box218LimitPerelmanDefectBoundStatement`: Perelman's monotonicity in integrated
  secant form on the limit: for `0 < a < b < c < d < T_∞`, the chart window
  `∫_{-c}^{-b} 2|s| ∫ |Ric + ∇²f - g/(2|s|)|² v dg_s ds` is at most
  `(b𝒩(b) - a𝒩(a))/(b - a) - (d𝒩(d) - c𝒩(c))/(d - c)`, `𝒩 = L.limitNash`.
* (Ae-2) `Box218ChartDefectUpgradeStatement`: if every such window vanishes, the identity holds
  `vol_{g_s}`-a.e. on every chart slice (time continuity, `v > 0`, frames).

With `𝒩 ≡ W` both secant slopes equal `W`, so every window vanishes (the glue).

*Models checked.* Gaussian `ℝⁿ`: `𝒩 ≡ 0`, the defect vanishes identically; both children hold
trivially. Non-soliton shrinking-sphere-type rows: the bound of (Ae-1) is the concavity gap of
`τ ↦ τ𝒩(τ)`, nonnegative, and positive exactly when `𝒩` is not constant on `[a, d]`.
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

/-! ## The weighted soliton defect on chart slices -/

section Defect

variable {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}

/-- **The squared soliton defect** `|Ric + ∇²f - g/(2|s|)|²_{g_s}` at `p` of the chart slice at `s`,
`f = box218FlowPotential L`: the Hilbert–Schmidt norm, read as the supremum over
`g_s`-orthonormal frames `e` of `∑ᵢⱼ B(eᵢ, eⱼ)²` (the sum is the same for every orthonormal
frame). -/
def box218ChartSolitonDefect (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (φ : SpacetimeChart L.limit.times L.flow.regularPart L.regSpacetime.time) (s : φ.times)
    (p : φ.Carrier) : ℝ≥0∞ :=
  ⨆ (e : Fin φ.dim → TangentSpace (𝓡 φ.dim) p)
    (_ : ∀ i j, (φ.metric s).inner p (e i) (e j) = if i = j then 1 else 0),
    ENNReal.ofReal (∑ i, ∑ j, (ricciTensor (φ.metric s) p (e i) (e j) +
      hessFun (φ.metric s) (fun q : φ.Carrier => box218FlowPotential L (φ (q, s)).val) p
        (e i) (e j) - (|(s : ℝ)|⁻¹ / 2) * (φ.metric s).inner p (e i) (e j)) ^ 2)

open scoped Classical in
/-- **The chart window of the weighted defect** over `τ ∈ (b, c)`, i.e. chart times
`t ∈ (-c, -b)`: `∫ 2|t| ∫ |Ric + ∇²f - g/(2|t|)|²_{g_t} v dg_t dt`, `v = box218FlowDensity L`
(so `v dg_t = dμ_{∞,t}` on the chart slice). Chart times outside `φ.times` contribute `0`. -/
def box218ChartDefectWindow (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (φ : SpacetimeChart L.limit.times L.flow.regularPart L.regSpacetime.time) (b c : ℝ) :
    ℝ≥0∞ :=
  ∫⁻ t in Ioo (-c) (-b),
    if ht : t ∈ φ.times then
      ∫⁻ p, ENNReal.ofReal (2 * |t|) * box218ChartSolitonDefect L φ ⟨t, ht⟩ p *
          ENNReal.ofReal (box218FlowDensity L (φ (p, ⟨t, ht⟩)).val)
        ∂(riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t))
    else 0

end Defect

/-! ## Children -/

/-- **Child (Ae-1): Perelman's monotonicity on the limit, integrated secant form.**
For `0 < a < b < c < d < T_∞` and every regular chart `φ`,
`∫_{-c}^{-b} 2|t| ∫ |Ric + ∇²f - g/(2|t|)|² dμ_{∞,t} dt ≤ (b𝒩(b) - a𝒩(a))/(b - a) -
(d𝒩(d) - c𝒩(c))/(d - c)`, `𝒩 = L.limitNash`.
*Source:* Theorem 15.69, proof second paragraph (l.5607–5614): Theorem 2.14, last sentence
(l.669–671; `L.Thm214Nash`, (N2): `𝒩_{(μ_{i,t})}(τ) → 𝒩_{x_∞}(τ)`), `Prop_NN_basic_properties`
(rows: `d/dτ (τ𝒩ᵢ) = 𝒲ᵢ`, `d𝒲ᵢ/dτ = -2τ ∫ |Ric + ∇²fᵢ - g/(2τ)|² dμᵢ`, Perelman for any
conjugate heat flow on a compact manifold), `Lem_integral_soliton_id`; Bamler II
(arXiv:2008.09298v2) Thm 9.31 (local smooth convergence of `gᵢ`, `vᵢ` on `ℛ`) with Fatou.
*Why true:* on row `i`, `Fᵢ(τ) = τ𝒩ᵢ(τ)` is concave with `Fᵢ' = 𝒲ᵢ`, so
`𝒲ᵢ(b) ≤ (Fᵢ(b) - Fᵢ(a))/(b - a)`, `𝒲ᵢ(c) ≥ (Fᵢ(d) - Fᵢ(c))/(d - c)` and
`∫_b^c 2τ ∫ |…|² dμᵢ dτ = 𝒲ᵢ(b) - 𝒲ᵢ(c)` is at most the row secant gap, which tends to the
limit secant gap by (N2). By smooth convergence on compact subsets of the chart image (where
`v > 0`, so `fᵢ → f` smoothly) and Fatou, the chart window is at most the `liminf`.
*Model:* Gaussian: both sides `0`. *Size:* large (rows: 150–250; Fatou passage: 300–450; split
next into (Ae-1r) the row secant bound and (Ae-1f) the chart Fatou passage). -/
def Box218LimitPerelmanDefectBoundStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf),
    ∀ φ ∈ L.regSpacetime.atlas, ∀ a b c d : ℝ, 0 < a → a < b → b < c → c < d →
      ENNReal.ofReal d < Tinf →
      box218ChartDefectWindow L φ b c ≤ ENNReal.ofReal
        ((b * L.limitNash b - a * L.limitNash a) / (b - a) -
          (d * L.limitNash d - c * L.limitNash c) / (d - c))

/-- **Child (Ae-2): vanishing windows give the identity a.e. on every slice.** If the weighted
defect window of a regular chart `φ` vanishes for all `0 < b < c < T_∞`, then on every chart
slice the soliton identity holds `vol_{g_s}`-a.e.
*Why true:* `φ.times` is open in `(-T_∞, 0)`, hence in `ℝ`. With `v > 0` on `ℛ`
(`Box218FlowDensityPosStatement`, true) and `v` smooth on the chart (conjugate heat equation,
`isConjugateHeatOn_regularPartConjugateDensity`), `f = -log v - const` is smooth on the chart, so
`(p, t) ↦ 2|t| |Ric + ∇²f - g/(2|t|)|² v` is continuous and nonnegative on `φ.Carrier × φ.times`;
its integral over every window vanishes, so it vanishes identically (Lebesgue `⊗` `vol_g`
charges open sets); hence the defect vanishes, and through a `g_s`-orthonormal frame every
`B(v, w) = 0`. (So the identity even holds at every point.)
*Model:* Gaussian: trivially. *Size:* 200–300 lines (joint continuity of the chart defect;
positivity of the product measure on open sets; frame expansion of a bilinear form). -/
def Box218ChartDefectUpgradeStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf),
    ∀ φ ∈ L.regSpacetime.atlas,
      (∀ b c : ℝ, 0 < b → b < c → ENNReal.ofReal c < Tinf →
        box218ChartDefectWindow L φ b c = 0) →
      ∀ s : φ.times,
        ∀ᵐ p ∂(riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric s)),
          ∀ v w : TangentSpace (𝓡 φ.dim) p,
            ricciTensor (φ.metric s) p v w +
                hessFun (φ.metric s) (fun q : φ.Carrier => box218FlowPotential L (φ (q, s)).val)
                  p v w =
              (|(s : ℝ)|⁻¹ / 2) * (φ.metric s).inner p v w

/-! ## The glue -/

/-- A real number strictly between `c` and `T_∞` when `c < T_∞`. -/
theorem box218_exists_real_gt_lt {c : ℝ} {Tinf : ℝ≥0∞} (hc : ENNReal.ofReal c < Tinf) :
    ∃ d : ℝ, c < d ∧ ENNReal.ofReal d < Tinf := by
  obtain ⟨r, -, hcr, hrT⟩ := ENNReal.lt_iff_exists_real_btwn.1 hc
  exact ⟨r, ((ENNReal.ofReal_lt_ofReal_iff'.1 hcr).1), hrT⟩

/-- The secant slope of `τ ↦ τ W` is `W`. -/
theorem box218_secant_const {a b W : ℝ} (hab : a < b) : (b * W - a * W) / (b - a) = W := by
  have h : b - a ≠ 0 := sub_ne_zero.2 hab.ne'
  rw [← sub_mul]
  exact mul_div_cancel_left₀ W h

/-- **(P1-b) `Box218FlowSolitonAeStatement`** over (Ae-1) the integrated Perelman secant bound
and (Ae-2) the window upgrade: with `𝒩 ≡ W` both secant slopes are `W`, so every window
vanishes. -/
theorem box218FlowSolitonAe_of_children (hD : Box218LimitPerelmanDefectBoundStatement)
    (hU : Box218ChartDefectUpgradeStatement) : Box218FlowSolitonAeStatement := by
  intro n _ Y₀ τ₀ Tinf L W hW φ hφ
  refine hU L φ hφ ?_
  intro b c hb hbc hc
  obtain ⟨d, hcd, hd⟩ := box218_exists_real_gt_lt hc
  have hbT : ENNReal.ofReal b < Tinf := (ENNReal.ofReal_le_ofReal hbc.le).trans_lt hc
  have ha : 0 < b / 2 := by positivity
  have hab : b / 2 < b := by linarith
  have haT : ENNReal.ofReal (b / 2) < Tinf :=
    (ENNReal.ofReal_le_ofReal hab.le).trans_lt hbT
  have h := hD L φ hφ (b / 2) b c d ha hab hbc hcd hd
  rw [hW (b / 2) ha haT, hW b hb hbT, hW c (hb.trans hbc) hc, hW d (by linarith) hd,
    box218_secant_const hab, box218_secant_const hcd, sub_self, ENNReal.ofReal_zero] at h
  exact le_antisymm h bot_le

end RicciFlow.Bamler.Structure
