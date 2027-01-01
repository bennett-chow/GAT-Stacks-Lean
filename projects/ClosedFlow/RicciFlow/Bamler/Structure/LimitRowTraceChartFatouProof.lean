/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabTraceIdentityProof
import RicciFlow.Bamler.Structure.RiemannianChartJacobianPointwiseProof

/-! # (2b-F): space-time chart Fatou for the trace defect, split (J700)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69
(`Thm_limit_from_selfsimilar`), proof second paragraph, "Passing these properties to the limit"
(l.5612–5613), with Bamler II (arXiv:2008.09298v2) Theorem 9.31 (`Thm_smooth_convergence` (a))
and Theorem 9.12(f) (`dν_{x₀;s} = K(x₀; ·) dg_s` on `ℛ_s`).

`LimitRowTraceChartFatouStatement` (`WeakBckwdsDevSlabTraceIdentityProof.lean:193`, frozen) is
closed here (`limitRowTraceChartFatou_of_box`) over

* (2b-F-box) `LimitRowTraceChartBoxStatement`: Theorem 9.31 read on a space-time chart box
  `(a, b) × c.Carrier`, `[a, b] ⊆ c.openTimes`, `b < 0`: a pull-back comparison family `Hₖ` for
  the integrand `τ (R + Δf - n/(2τ))² K(x₀; ·)` whose box integrals are bounded by the row trace
  defects on `[T - (-a), T - (-b)]`;

and (2b-F-fat), PROVED here in generic form for reuse (in particular by (T-2)
`Thm1569TensorLimitPassageStatement`, `Thm1569TensorSplit.lean:231`):

* `ae_slice_lintegral_eq_zero_of_spaceTimeFatou`: for a family of slice measures `μ t`, a
  comparison family `Hₖ ≥ 0` with `f t ≤ liminf Hₖ t` `μ t`-a.e. on a.e. slice and
  `∫ ∫ Hₖ dμ_t dν(t) → 0`, the slice integrals `∫ f t dμ_t` vanish for `ν`-a.e. `t`
  (Fatou on the slices, then Fatou in time);
* `exists_seq_mem_Ioo_tendsto_of_ae_restrict`: a property holding a.e. on `(a, b)` holds along a
  sequence tending to any `s ∈ (a, b)` (`Measure.dense_of_ae`);
* `exists_seq_slice_lintegral_eq_zero_of_spaceTimeFatou`: the two together on a box `(a, b)`.

Also `exists_Icc_subset_openTimes_of_neg` (a relatively open chart time `s < 0` of a pair with
times `(-∞, 0]` lies inside a closed chart time interval `[a, b] ⊆ c.openTimes`, `b < 0`), and the
consumers `limitRowTracePassage_of_box`, `weakBckwdsDevSlabPotentialSelfSimilar_of_traceBox`
((G-b) over (2b-F-box) and (2b-C) only, (w3b-loc) being the proved
`riemannianChartJacobianImageLocal`).

No `hstar`, `NashRowOriginalRadius*`, `hessTensorAt` (in statements), unproved (g)-type
Statement, SC, SC-a, FX, WC1, WC2, PW-*, K′, D, D-K, K1, K1-a, `LemWeakBckwdsPseudo`,
`CurvBall` lemma, `Box216BridgeTransport`, `Thm1569PoleNashConvergenceStatement`,
`Thm1569PoleTopSingularNullStatement`, CSR`(n, Δ ≥ 2)`, `hDevWA` or spine box is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE

/-! ## (2b-F-fat), generic -/

namespace RicciFlow.Bamler.Structure

/-- **Space-time Fatou on slices (generic).** Let `ν` be a measure on `ℝ` (times), `μ t` measures
on a fixed space `X` (slices), `f t ≥ 0` the limit integrand and `Hₖ t ≥ 0` a comparison family
with `f t ≤ liminf_k Hₖ t` `μ t`-a.e. for `ν`-a.e. `t`. If the slice integrals
`t ↦ ∫ Hₖ t dμ_t` are `ν`-a.e.-measurable and their `ν`-integrals are eventually at most
`dₖ → 0`, then `∫ f t dμ_t = 0` for `ν`-a.e. `t`. No measurability of `f` is needed. -/
theorem ae_slice_lintegral_eq_zero_of_spaceTimeFatou {X : Type*} [MeasurableSpace X]
    {ν : Measure ℝ} {μ : ℝ → Measure X} {f : ℝ → X → ℝ≥0∞} {H : ℕ → ℝ → X → ℝ≥0∞}
    {d : ℕ → ℝ≥0∞}
    (hHm : ∀ k, ∀ᵐ t ∂ν, AEMeasurable (H k t) (μ t))
    (hle : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ t, f t x ≤ liminf (fun k => H k t x) atTop)
    (hGm : ∀ k, AEMeasurable (fun t => ∫⁻ x, H k t x ∂μ t) ν)
    (hd : Tendsto d atTop (𝓝 0))
    (hint : ∀ᶠ k in atTop, ∫⁻ t, ∫⁻ x, H k t x ∂μ t ∂ν ≤ d k) :
    ∀ᵐ t ∂ν, ∫⁻ x, f t x ∂μ t = 0 := by
  have h0 : ∫⁻ t, liminf (fun k => ∫⁻ x, H k t x ∂μ t) atTop ∂ν = 0 := by
    refine le_antisymm ?_ bot_le
    calc _ ≤ liminf (fun k => ∫⁻ t, ∫⁻ x, H k t x ∂μ t ∂ν) atTop := lintegral_liminf_le' hGm
      _ ≤ liminf d atTop := liminf_le_liminf hint
      _ = 0 := hd.liminf_eq
  have hae : (fun t => liminf (fun k => ∫⁻ x, H k t x ∂μ t) atTop) =ᵐ[ν] 0 :=
    (lintegral_eq_zero_iff' (AEMeasurable.liminf hGm)).1 h0
  filter_upwards [hae, ae_all_iff.2 hHm, hle] with t ht hHt hlet
  refine le_antisymm ?_ bot_le
  calc ∫⁻ x, f t x ∂μ t ≤ ∫⁻ x, liminf (fun k => H k t x) atTop ∂μ t := lintegral_mono_ae hlet
    _ ≤ liminf (fun k => ∫⁻ x, H k t x ∂μ t) atTop := lintegral_liminf_le' hHt
    _ = 0 := ht

/-- **Good times along a sequence (generic).** A property holding for a.e. `t ∈ (a, b)` holds
along a sequence in `(a, b)` tending to any given `s ∈ (a, b)`. -/
theorem exists_seq_mem_Ioo_tendsto_of_ae_restrict {P : ℝ → Prop} {a b s : ℝ}
    (hs : s ∈ Ioo a b) (hP : ∀ᵐ t ∂(volume.restrict (Ioo a b)), P t) :
    ∃ σ : ℕ → ℝ, (∀ k, σ k ∈ Ioo a b ∧ P (σ k)) ∧ Tendsto σ atTop (𝓝 s) := by
  have h1 : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ioo a b → P t :=
    (ae_restrict_iff' measurableSet_Ioo).1 hP
  have hcl := (Measure.dense_of_ae h1).open_subset_closure_inter isOpen_Ioo hs
  obtain ⟨σ, hσ, hlim⟩ := mem_closure_iff_seq_limit.1 hcl
  exact ⟨σ, fun k => ⟨(hσ k).1, (hσ k).2 (hσ k).1⟩, hlim⟩

/-- **(2b-F-fat) Space-time Fatou on a box, with a sequence of good times (generic).** On the
time box `(a, b) ∋ s` with Lebesgue measure: if `f t ≤ liminf_k Hₖ t` `μ t`-a.e. for every
`t ∈ (a, b)`, the `Hₖ t` are `μ t`-a.e.-measurable, the slice integrals of `Hₖ` are
a.e.-measurable in `t`, and `∫_a^b ∫ Hₖ t dμ_t dt ≤ dₖ → 0` eventually, then there are times
`σₖ ∈ (a, b)`, `σₖ → s`, with `∫ f σₖ dμ_{σₖ} = 0`. -/
theorem exists_seq_slice_lintegral_eq_zero_of_spaceTimeFatou {X : Type*} [MeasurableSpace X]
    {μ : ℝ → Measure X} {f : ℝ → X → ℝ≥0∞} {H : ℕ → ℝ → X → ℝ≥0∞} {d : ℕ → ℝ≥0∞}
    {a b s : ℝ} (hs : s ∈ Ioo a b)
    (hHm : ∀ k, ∀ t ∈ Ioo a b, AEMeasurable (H k t) (μ t))
    (hle : ∀ t ∈ Ioo a b, ∀ᵐ x ∂μ t, f t x ≤ liminf (fun k => H k t x) atTop)
    (hGm : ∀ k, AEMeasurable (fun t => ∫⁻ x, H k t x ∂μ t) (volume.restrict (Ioo a b)))
    (hd : Tendsto d atTop (𝓝 0))
    (hint : ∀ᶠ k in atTop, ∫⁻ t in Ioo a b, ∫⁻ x, H k t x ∂μ t ≤ d k) :
    ∃ σ : ℕ → ℝ, (∀ k, σ k ∈ Ioo a b ∧ ∫⁻ x, f (σ k) x ∂μ (σ k) = 0) ∧
      Tendsto σ atTop (𝓝 s) :=
  exists_seq_mem_Ioo_tendsto_of_ae_restrict hs
    (ae_slice_lintegral_eq_zero_of_spaceTimeFatou
      (fun k => ae_restrict_of_forall_mem measurableSet_Ioo (hHm k))
      (ae_restrict_of_forall_mem measurableSet_Ioo hle) hGm hd hint)

/-! ## Chart boxes -/

section Chart

attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf

variable {I : Set ℝ}

open scoped Classical in
/-- **The chart trace integrand** `τ (R + Δf - n/(2τ))² K(x₀; ·)` at `c(p, t)`, `τ = -t`,
`f = thm1569Potential F n x₀` (`0` at times outside the chart). -/
def limitChartTraceIntegrand (F : MetricFlow.{u} I) (n : ℕ) (x₀ : F.SpaceTime)
    (c : F.RegularChart) (t : ℝ) (p : c.Carrier) : ℝ≥0∞ :=
  if ht : t ∈ c.times then
    ENNReal.ofReal (-t * ((limitChartTraceValue F n x₀ c ht p - (n : ℝ) / (2 * -t)) ^ 2 *
      thm1569ChartKernel F x₀ c ht p))
  else 0

/-- **A chart box around a negative relatively open chart time.** For a metric flow pair over
`(-∞, 0]` with times `(-∞, 0]`, a relatively open chart time `s < 0` lies in `(a, b)` for some
`[a, b] ⊆ c.openTimes` with `b < 0`. -/
theorem exists_Icc_subset_openTimes_of_neg {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (hI0 : R.times = Iic 0) (c : R.flow.RegularChart) {s : ℝ} (hs : s ∈ c.openTimes)
    (hs0 : s < 0) : ∃ a b : ℝ, a < s ∧ s < b ∧ b < 0 ∧ Icc a b ⊆ c.openTimes := by
  have hRn : R.times ∈ 𝓝 s := by rw [hI0]; exact Iic_mem_nhds hs0
  have hcn : c.times ∈ 𝓝 s := by
    have h := hs.2
    rw [nhdsWithin_eq_nhds.2 hRn] at h
    exact h
  obtain ⟨ε, hε, hball⟩ :=
    Metric.mem_nhds_iff.1 (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 hcn))
  have hδ0 : 0 < min (ε / 2) (-s / 2) := lt_min (half_pos hε) (by linarith)
  have hδε : min (ε / 2) (-s / 2) < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hδs : min (ε / 2) (-s / 2) ≤ -s / 2 := min_le_right _ _
  refine ⟨s - min (ε / 2) (-s / 2), s + min (ε / 2) (-s / 2), by linarith, by linarith,
    by linarith, fun t ht => ?_⟩
  have htb : t ∈ interior c.times := by
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  exact ⟨interior_subset htb, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 htb)⟩

end Chart

/-! ## (2b-F-box) and the glue -/

section Box

attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **(2b-F-box) Theorem 9.31 read on a space-time chart box: the pull-back comparison family
for the trace defect.** In the setting of `LimitRowTraceChartFatouStatement`, for a regular chart
`c` and a box `[a, b] ⊆ c.openTimes`, `a < b < 0`, there are `Hₖ : ℝ → c.Carrier → [0, ∞]` with
`Hₖ t` `vol_{g_t}`-a.e.-measurable, `τ (R + Δf - n/(2τ))² K(x₀; ·) ≤ liminf Hₖ t`
`vol_{g_t}`-a.e. at every `t ∈ (a, b)` (`limitChartTraceIntegrand`, `τ = -t`), the slice integrals
`t ↦ ∫ Hₖ t dg_t` a.e.-measurable on `(a, b)`, and eventually
`∫_a^b ∫ Hₖ t dg_t dt ≤ limitRowTraceDefect (Z (φ k)) (-b) (-a)` (row times `[T + a, T + b]`).

*Source:* Bamler II (arXiv:2008.09298v2) Theorem 9.31 (`Thm_smooth_convergence`, (a)), here via
the proved `limitRowSmoothConvergenceAlong'` along `φ` on a window `(a', 0) ∋ [a, b]`
(`Thm1569WindowSetting`); `Cor_RRstar_RR` (l.5264, `ℛ ⊆ ℛ*` via CSR(n,1)); Theorem 9.12(f).
*Why true.* `c.toSpaceTime` maps `c.Carrier × [a, b]` into `ℛ` (`c.isRegularPoint`). Take the
time-preserving maps `ψₖ` of Thm 9.31 on the exhaustion `Uₖ` of `ℛ` (limit time `t` to row time
`Tₖ + t`) and `Hₖ(t, p) = 1_{Uₖ} ofReal(τ (trₖ - n/(2τ))² (vₖ ∘ ψₖ) Jₖ)` at `c(p, t)`, `trₖ` the
row trace `R + Δfₖ`, `vₖ` the row kernel density, `Jₖ = dvol(ψₖ^* gₖ)/dvol(g_t)`. Every
`c(p, t)` lies in `Uₖ` eventually, `ψₖ^* gₖ → g` and `vₖ ∘ ψₖ → K(x₀; ·) > 0` in `C^∞_loc`, so
the potentials converge in `C²` (as the proved `Thm1569ChartSlicePotentialC2Statement`) and
`Hₖ → limitChartTraceIntegrand` pointwise. Injectivity of `ψₖ`, the area formula
(`riemannianChartJacobianImageLocal`) and the translation `t ↦ Tₖ + t` give
`∫_a^b ∫ Hₖ dg_t dt ≤ ∫_{Tₖ+a}^{Tₖ+b} ∫ τ(trₖ - n/(2τ))² dν^k_t dt`. `t ↦ ∫ Hₖ t dg_t` is the row
slice integral of a jointly continuous integrand over the open set `ψₖ(Uₖ)`, hence lower
semicontinuous. A nonempty chart has `c.dim = dim E`; an empty one is vacuous (`Hₖ = 0`).
*Model:* Gaussian limit: every integrand vanishes, `Hₖ = 0`.
*Size:* 200–300; split as (Sc-2a1)/(Sc-2a1-i): (box-i) the slice comparison at each
`t ∈ (a, b)` (Thm 9.31 on a chart slice, the space-time version of
`Thm1569ScalarChartPullbackStatement`), (box-ii) joint measurability in `t` and the time
translation of the row defect (60–100). -/
def LimitRowTraceChartBoxStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 →
        ∀ (c : R.flow.RegularChart) (a b : ℝ), a < b → b < 0 → Icc a b ⊆ c.openTimes →
          ∃ H : ℕ → ℝ → c.Carrier → ℝ≥0∞,
            (∀ k, ∀ t ∈ Ioo a b,
              AEMeasurable (H k t) (riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric t))) ∧
            (∀ t ∈ Ioo a b,
              ∀ᵐ p ∂(riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric t)),
                limitChartTraceIntegrand R.flow (Module.finrank ℝ E) x₀ c t p ≤
                  liminf (fun k => H k t p) atTop) ∧
            (∀ k, AEMeasurable
              (fun t => ∫⁻ p, H k t p
                ∂(riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric t)))
              (volume.restrict (Ioo a b))) ∧
            ∀ᶠ k in atTop,
              ∫⁻ t in Ioo a b, ∫⁻ p, H k t p
                  ∂(riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric t)) ≤
                limitRowTraceDefect (Z (φ k)) (-b) (-a)

/-- **(2b-F) `LimitRowTraceChartFatouStatement` over (2b-F-box).** Choose a box
`[a, b] ⊆ c.openTimes`, `a < s < b < 0` (`exists_Icc_subset_openTimes_of_neg`); (2b-F-box) and the
generic (2b-F-fat) `exists_seq_slice_lintegral_eq_zero_of_spaceTimeFatou` with the row trace
defects on `[T + a, T + b]` (`→ 0` by hypothesis) give `σₖ ∈ (a, b)`, `σₖ → s`, with
`∫ τ (R + Δf - n/(2τ))² K dg_{σₖ} = 0`; divide by `τ = -σₖ > 0`. -/
theorem limitRowTraceChartFatou_of_box (hbox : LimitRowTraceChartBoxStatement.{u} E) :
    LimitRowTraceChartFatouStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ hW x₀ hx₀ hdef c s hs hs0
  have hI0 : R.times = Iic 0 := hZ.2.1
  obtain ⟨a, b, has, hsb, hb0, habo⟩ := exists_Icc_subset_openTimes_of_neg hI0 c hs hs0
  obtain ⟨H, hHm, hHle, hGm, hHint⟩ :=
    hbox Y Z hlim φ R C hZ hW x₀ hx₀ c a b (has.trans hsb) hb0 habo
  have hd := hdef (-b) (-a) (by linarith) (by linarith)
  obtain ⟨σ, hσ, hσs⟩ := exists_seq_slice_lintegral_eq_zero_of_spaceTimeFatou
    (μ := fun t => riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric t))
    (f := limitChartTraceIntegrand R.flow (Module.finrank ℝ E) x₀ c) (H := H)
    ⟨has, hsb⟩ hHm hHle hGm hd hHint
  have hσo : ∀ k, σ k ∈ c.openTimes := fun k => habo (Ioo_subset_Icc_self (hσ k).1)
  refine ⟨σ, hσo, hσs, fun k => (hσ k).1.2.trans hb0, fun k => ?_⟩
  have hτ : 0 < -σ k := by linarith [(hσ k).1.2]
  have h0 := (hσ k).2
  simp only [limitChartTraceIntegrand, dite_eq_left (hσo k).1, ENNReal.ofReal_mul hτ.le] at h0
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h0
  exact (mul_eq_zero.1 h0).resolve_left (ENNReal.ofReal_pos.2 hτ).ne'

/-- **(Gb-2b) `LimitRowTracePassageStatement` over (2b-F-box) and (2b-C).** -/
theorem limitRowTracePassage_of_box (hbox : LimitRowTraceChartBoxStatement.{u} E)
    (hcont : LimitChartTraceTimeContinuityStatement.{u}) :
    LimitRowTracePassageStatement.{u} E :=
  limitRowTracePassage_of_children (limitRowTraceChartFatou_of_box hbox) hcont

/-- **(G-b) `WeakBckwdsDevSlabPotentialSelfSimilarStatement` over (2b-F-box) and (2b-C)**:
(w3b-loc) is the proved `riemannianChartJacobianImageLocal` (J686) and (2b-F) is
`limitRowTraceChartFatou_of_box`. -/
theorem weakBckwdsDevSlabPotentialSelfSimilar_of_traceBox
    (hbox : LimitRowTraceChartBoxStatement.{u} E)
    (hcont : LimitChartTraceTimeContinuityStatement.{u}) :
    WeakBckwdsDevSlabPotentialSelfSimilarStatement.{u} E :=
  weakBckwdsDevSlabPotentialSelfSimilar_of_openLeaves (riemannianChartJacobianImageLocal E)
    (limitRowTraceChartFatou_of_box hbox) hcont

end Box

end RicciFlow.Bamler.Structure
