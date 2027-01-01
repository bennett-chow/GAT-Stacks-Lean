/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box218FlowSolitonAeSplit

/-! # Box 2.18, child (Ae-1): the integrated Perelman secant bound on the limit, split

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Theorem 2.18 (l.746–772), first identity of
(2.19), via Theorem 15.69 (`Thm_limit_from_selfsimilar`, l.5581), proof second paragraph
(l.5607–5614): `𝒩_i → W` gives `𝒲_i → W`, and the almost selfsimilar identities follow from
`Prop_NN_basic_properties` (l.1851, (`eq_NN_basic_2`), (`eq_ddt_2_NN`)) and are passed to the limit.

`Box218LimitPerelmanDefectBoundStatement` (`Box218FlowSolitonAeSplit.lean:101`, frozen) is closed
here (`box218LimitPerelmanDefectBound_of_children`) over three children, stated with the row
objects defined below (the potential `fᵢ` of `μᵢ`, the row soliton defect and its window):

* (A1-row) `Box218RowPerelmanWindowStatement`: on row `i`, for `0 < a < b < c < d < T_i`, the row
  window `∫_b^c 2τ ∫ |Ric + ∇²fᵢ - g/(2τ)|² dμ_{i,-τ} dτ` is at most the row secant gap of
  `τ ↦ τ𝒩ᵢ(τ)`. It is closed in turn (`box218RowPerelmanWindow_of_wEntropy`) over
  (A1-row-W) `Box218RowWEntropyStatement` (Perelman: `(τ𝒩ᵢ)' = 𝒲ᵢ`, `𝒲ᵢ` nonincreasing, window
  `= 𝒲ᵢ(b) - 𝒲ᵢ(c)`) by the proved mean value lemma `box218_secant_gap_of_antitone_deriv`.
* (A1-lim) `Box218RowNashTendstoStatement`: (N2) of Theorem 2.14, `𝒩ᵢ(τ) → 𝒩_∞(τ)`; it is the
  second conjunct of `L.Thm214Nash` (`box218RowNashTendsto_of_thm214Nash`).
* (A1-fatou) `Box218ChartRowFatouStatement`: the chart window of the limit is at most the
  `liminf` of the row windows.

*Models checked.* Gaussian limit: `𝒩_∞ ≡ 0` and the limit defect vanishes; the row windows are
nonnegative and bounded by the row gaps, which tend to `0` by (N2). For a fixed compact row the
gap is the concavity gap of `τ ↦ τ𝒩ᵢ(τ)` (nonnegative).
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

/-! ## The row objects -/

section Row

variable {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}

open scoped Classical in
/-- **The potential `fᵢ` of `μᵢ` at time `t`**: `fᵢ = -log vᵢ - (n/2) log(4π|t|)`, i.e.
`dμ_{i,t} = (4π|t|)^{-n/2} e^{-fᵢ} dg_{i,t}`, the density
`vᵢ(z, t) = ∫ K_i(y, t/2; z, t) dμ_{i,t/2}(y)` being read through the reproduction formula as in
`SmoothSeq.rowNash` (with `τ = -t`). Junk value `0` unless `t, t/2 ∈ (-T_i, 0)`. -/
def box218RowPotential (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (i : ℕ) (t : ℝ)
    (z : L.toSmoothSeq.M i) : ℝ :=
  if h : t ∈ limitTimes (L.toSmoothSeq.T i) ∧ t / 2 ∈ limitTimes (L.toSmoothSeq.T i) then
    -Real.log (∫ y : (L.toSmoothSeq.rowFlow i).Slice ⟨t / 2, h.2⟩, L.K i y (t / 2) z t
        ∂((L.toSmoothSeq.μ i).probability ⟨t / 2, h.2⟩ : Measure _)) -
      (n : ℝ) / 2 * Real.log (4 * Real.pi * |t|)
  else 0

/-- **The squared soliton defect of row `i`** `|Ric + ∇²fᵢ - g/(2|t|)|²_{g_{i,t}}` at `p`: the
Hilbert–Schmidt norm, read as the supremum over `g_{i,t}`-orthonormal frames, as in
`box218ChartSolitonDefect`. -/
def box218RowSolitonDefect (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (i : ℕ) (t : ℝ)
    (p : L.toSmoothSeq.M i) : ℝ≥0∞ :=
  ⨆ (e : Fin n → TangentSpace (𝓡 n) p)
    (_ : ∀ j k, (L.g i t).inner p (e j) (e k) = if j = k then 1 else 0),
    ENNReal.ofReal (∑ j, ∑ k, (ricciTensor (L.g i t) p (e j) (e k) +
      hessFun (L.g i t) (box218RowPotential L i t) p (e j) (e k) -
        (|t|⁻¹ / 2) * (L.g i t).inner p (e j) (e k)) ^ 2)

open scoped Classical in
/-- **The row window of the weighted defect** over `τ ∈ (b, c)`, i.e. times `t ∈ (-c, -b)`:
`∫ 2|t| ∫ |Ric + ∇²fᵢ - g/(2|t|)|² dμ_{i,t} dt`. Times outside `(-T_i, 0)` contribute `0`. -/
def box218RowDefectWindow (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (i : ℕ) (b c : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioo (-c) (-b),
    if ht : t ∈ limitTimes (L.toSmoothSeq.T i) then
      ∫⁻ p : (L.toSmoothSeq.rowFlow i).Slice ⟨t, ht⟩,
          ENNReal.ofReal (2 * |t|) * box218RowSolitonDefect L i t p
        ∂((L.toSmoothSeq.μ i).probability ⟨t, ht⟩ : Measure _)
    else 0

/-- **The row secant gap** of `F_i(τ) = τ𝒩ᵢ(τ)`:
`(F_i(b) - F_i(a))/(b - a) - (F_i(d) - F_i(c))/(d - c)`. -/
def box218RowSecantGap (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (i : ℕ) (a b c d : ℝ) : ℝ :=
  (b * L.toSmoothSeq.rowNash i b - a * L.toSmoothSeq.rowNash i a) / (b - a) -
    (d * L.toSmoothSeq.rowNash i d - c * L.toSmoothSeq.rowNash i c) / (d - c)

end Row

/-! ## Children -/

/-- **Child (A1-row-W): Perelman's identities on a row.** For `0 < a < d < T_i` there is a
function `W` (Perelman's `𝒲ᵢ(τ) = 𝒲[g_{i,-τ}, fᵢ(·, -τ), τ]`) with
`d/dτ (τ𝒩ᵢ(τ)) = W(τ)` on `[a, d]`, `W` nonincreasing on `[a, d]`, and the row window equal to
`W(b) - W(c)` for `a ≤ b < c ≤ d`.
*Source:* Bamler III `Prop_NN_basic_properties` (l.1851–1873; Bamler I, arXiv:2008.07093,
`HK08-arxiv-3.tex` l.987), (`eq_NN_basic_2`) and (`eq_ddt_2_NN`):
`(τ𝒩)' = 𝒲`, `(τ𝒩)'' = -2τ ∫ |Ric + ∇²f - g/(2τ)|² dν`. These are stated there for the kernel
based at a point; the computation uses only that `u = (4πτ)^{-n/2} e^{-f}` is a positive
solution of the conjugate heat equation with `τ = -t`, which holds for `μᵢ` on the compact
smooth row (its density `vᵢ` is the reproduction integral of the positive heat kernel).
*Why true:* `d/dτ ∫ f u dg = ∫ (R + |∇f|²) u dg - n/(2τ)` gives `(τ𝒩ᵢ)' = 𝒲ᵢ`; Perelman's
monotonicity gives `𝒲ᵢ' = -2τ ∫ |…|² dμ ≤ 0`; integrate over `[b, c]` (substitute `t = -τ`).
*Model (identities only):* a static flat torus of volume `V` with `μ` uniform:
`f = log V - (n/2) log(4πτ)`, `𝒩 = f - n/2`, `𝒲 = f - n = (τ𝒩)'`, `𝒲' = -n/(2τ)`, defect
`|g/(2τ)|² = n/(4τ²)`; both sides of the window identity equal `∫_b^c n/(2τ) dτ`.
*Size:* 250–400 lines (split next: the two derivative identities; the FTC passage with the
lintegral). -/
def Box218RowWEntropyStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (i : ℕ) (a d : ℝ), 0 < a → a < d → ENNReal.ofReal d < L.toSmoothSeq.T i →
      ∃ W : ℝ → ℝ,
        (∀ τ ∈ Icc a d, HasDerivAt (fun σ => σ * L.toSmoothSeq.rowNash i σ) (W τ) τ) ∧
        AntitoneOn W (Icc a d) ∧
        ∀ b c : ℝ, a ≤ b → b < c → c ≤ d →
          box218RowDefectWindow L i b c = ENNReal.ofReal (W b - W c)

/-- **Child (A1-row): the row secant bound.** On row `i`, for `0 < a < b < c < d < T_i`, the row
window over `(b, c)` is at most the row secant gap of `τ ↦ τ𝒩ᵢ(τ)`.
*Source and why true:* as (A1-row-W), with the concavity of `τ𝒩ᵢ` (proved here from (A1-row-W):
`box218RowPerelmanWindow_of_wEntropy`). -/
def Box218RowPerelmanWindowStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (i : ℕ) (a b c d : ℝ), 0 < a → a < b → b < c → c < d →
      ENNReal.ofReal d < L.toSmoothSeq.T i →
      box218RowDefectWindow L i b c ≤ ENNReal.ofReal (box218RowSecantGap L i a b c d)

/-- **Child (A1-lim): (N2), the row Nash entropies converge.** For `τ ∈ (0, T_∞)`,
`𝒩_{(μ_{i,t})}(τ) → 𝒩_{x_∞}(τ)`.
*Source:* Bamler III Theorem 2.14, last sentence (l.669–671); it is the second conjunct of
`NoncollapsedRFLimit.Thm214Nash` (`box218RowNashTendsto_of_thm214Nash`), and
`Box27RowNashStatement` (`Box27.lean:86`) gives it under its setting and null hypotheses.
*Model:* Gaussian: both sides `0`. -/
def Box218RowNashTendstoStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (τ : ℝ), 0 < τ → ENNReal.ofReal τ < Tinf →
      Tendsto (fun i => L.toSmoothSeq.rowNash i τ) atTop (𝓝 (L.limitNash τ))

/-- **Child (A1-fatou): the chart Fatou passage.** For a regular chart `φ` and
`0 < b < c < T_∞`, the chart window of the limit is at most the `liminf` of the row windows.
*Source:* Bamler II (arXiv:2008.09298v2, `synthflow31-arxiv-2.tex`) Theorem 9.31
(`Thm_smooth_convergence`, l.5430–5445, (a)): exhaustion `U_k` of `ℛ*`, diffeomorphisms
`ψ_k : U_k → V_k ⊂ ℛ^k` with `ψ_k^* gᵏ → g^∞`, `vᵏ ∘ ψ_k → v^∞` in `C^{[ε_k⁻¹]}(U_k)`; and
`ℛ* = ℛ` in the noncollapsed setting (Bamler III; per protocol obtain `ℛ ⊂ ℛ*` only via
`CSR(n,1)` or the per-row lower bound).
*Why true:* on a compact `K ⋐ φ`-image (time-compact in `(-c, -b)`), `v > 0` and the convergence
is smooth, so `fₖ ∘ ψ_k → f` smoothly and the weighted defect converges uniformly; the `K`-part of
the chart window is the limit of the `ψ_k(K)`-parts of the row windows, each at most the full
row window. Exhaust the chart by compacts (monotone convergence). If Theorem 9.31 is only used
along subsequences, apply it to a subsequence realizing the `liminf`.
*Model:* Gaussian: left side `0`. *Size:* 300–450 lines (generic Fatou part ≤ 150). -/
def Box218ChartRowFatouStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf),
    ∀ φ ∈ L.regSpacetime.atlas, ∀ b c : ℝ, 0 < b → b < c → ENNReal.ofReal c < Tinf →
      box218ChartDefectWindow L φ b c ≤ liminf (fun i => box218RowDefectWindow L i b c) atTop

/-! ## The real-analysis part and the glue -/

/-- **The secant gap of a concave function.** If `F' = W` on `[a, d]` and `W` is nonincreasing
there, then for `a < b < c < d`, `W(b) - W(c)` is at most
`(F(b) - F(a))/(b - a) - (F(d) - F(c))/(d - c)` (mean value theorem on `[a, b]` and `[c, d]`). -/
theorem box218_secant_gap_of_antitone_deriv {F W : ℝ → ℝ} {a b c d : ℝ} (hab : a < b)
    (hbc : b < c) (hcd : c < d) (hF : ∀ τ ∈ Icc a d, HasDerivAt F (W τ) τ)
    (hW : AntitoneOn W (Icc a d)) :
    W b - W c ≤ (F b - F a) / (b - a) - (F d - F c) / (d - c) := by
  have hcont : ∀ x y, a ≤ x → y ≤ d → ContinuousOn F (Icc x y) := fun x y hx hy τ hτ =>
    (hF τ ⟨hx.trans hτ.1, hτ.2.trans hy⟩).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope F W hab
    (hcont a b le_rfl (by linarith)) fun x hx => hF x ⟨hx.1.le, by linarith [hx.2]⟩
  obtain ⟨η, hη, hηeq⟩ := exists_hasDerivAt_eq_slope F W hcd
    (hcont c d (by linarith) le_rfl) fun x hx => hF x ⟨by linarith [hx.1], hx.2.le⟩
  have h1 : W b ≤ W ξ :=
    hW ⟨hξ.1.le, by linarith [hξ.2]⟩ ⟨hab.le, by linarith⟩ hξ.2.le
  have h2 : W η ≤ W c :=
    hW ⟨by linarith, hcd.le⟩ ⟨by linarith [hη.1], hη.2.le⟩ hη.1.le
  rw [← hξeq, ← hηeq]
  linarith

/-- **(A1-row) over (A1-row-W)**: the window is `𝒲ᵢ(b) - 𝒲ᵢ(c)`, at most the secant gap by
concavity of `τ𝒩ᵢ`. -/
theorem box218RowPerelmanWindow_of_wEntropy (h : Box218RowWEntropyStatement) :
    Box218RowPerelmanWindowStatement := by
  intro n _ Y₀ τ₀ Tinf L i a b c d ha hab hbc hcd hd
  obtain ⟨W, hF, hW, hwin⟩ := h L i a d ha (by linarith) hd
  rw [hwin b c hab.le hbc hcd.le]
  exact ENNReal.ofReal_le_ofReal (box218_secant_gap_of_antitone_deriv hab hbc hcd hF hW)

/-- **(A1-lim) from Theorem 2.14**: (N2) is the second conjunct of `L.Thm214Nash`. -/
theorem box218RowNashTendsto_of_thm214Nash
    (h : ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
      (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf), L.Thm214Nash) :
    Box218RowNashTendstoStatement :=
  fun L τ hτ hτT => (h L).2 τ hτ hτT

/-- **(Ae-1) `Box218LimitPerelmanDefectBoundStatement`** over (A1-row), (A1-lim) and
(A1-fatou): chart window `≤ liminf` row windows `≤ liminf` row gaps `=` limit gap. -/
theorem box218LimitPerelmanDefectBound_of_children (hR : Box218RowPerelmanWindowStatement)
    (hN : Box218RowNashTendstoStatement) (hF : Box218ChartRowFatouStatement) :
    Box218LimitPerelmanDefectBoundStatement := by
  intro n _ Y₀ τ₀ Tinf L φ hφ a b c d ha hab hbc hcd hd
  have hτ : ∀ τ : ℝ, τ ≤ d → ENNReal.ofReal τ < Tinf := fun τ hτd =>
    (ENNReal.ofReal_le_ofReal hτd).trans_lt hd
  have hb : 0 < b := ha.trans hab
  have hc : 0 < c := hb.trans hbc
  have hd0 : 0 < d := hc.trans hcd
  have Na := hN L a ha (hτ a (by linarith))
  have Nb := hN L b hb (hτ b (by linarith))
  have Nc := hN L c hc (hτ c hcd.le)
  have Nd := hN L d hd0 hd
  have hlim : Tendsto (fun i => box218RowSecantGap L i a b c d) atTop
      (𝓝 ((b * L.limitNash b - a * L.limitNash a) / (b - a) -
        (d * L.limitNash d - c * L.limitNash c) / (d - c))) :=
    (((Nb.const_mul b).sub (Na.const_mul a)).div_const (b - a)).sub
      (((Nd.const_mul d).sub (Nc.const_mul c)).div_const (d - c))
  have hev : ∀ᶠ i in atTop, ENNReal.ofReal d < L.toSmoothSeq.T i :=
    L.T_tendsto.eventually (lt_mem_nhds hd)
  calc box218ChartDefectWindow L φ b c
      ≤ liminf (fun i => box218RowDefectWindow L i b c) atTop :=
        hF L φ hφ b c hb hbc (hτ c hcd.le)
    _ ≤ liminf (fun i => ENNReal.ofReal (box218RowSecantGap L i a b c d)) atTop :=
        liminf_le_liminf (hev.mono fun i hi => hR L i a b c d ha hab hbc hcd hi)
    _ = _ := (ENNReal.tendsto_ofReal hlim).liminf_eq

/-- **(Ae-1)** over (A1-row-W), (A1-lim) and (A1-fatou). -/
theorem box218LimitPerelmanDefectBound_of_leaves (hW : Box218RowWEntropyStatement)
    (hN : Box218RowNashTendstoStatement) (hF : Box218ChartRowFatouStatement) :
    Box218LimitPerelmanDefectBoundStatement :=
  box218LimitPerelmanDefectBound_of_children (box218RowPerelmanWindow_of_wEntropy hW) hN hF

end RicciFlow.Bamler.Structure
