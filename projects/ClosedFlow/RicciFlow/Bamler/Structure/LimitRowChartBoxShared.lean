/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569TensorFatouProof

/-! # One shared chart-box lemma for (2b-F-box) and (T-2-box) (J716)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69
(`Thm_limit_from_selfsimilar`, l.5581), proof second paragraph, "Passing these properties to the
limit" (l.5612–5613), with Bamler II (arXiv:2008.09298v2) Theorem 9.31
(`Thm_smooth_convergence` (a)) and Theorem 9.12(f).

Both open box statements

* (2b-F-box) `LimitRowTraceChartBoxStatement` (`LimitRowTraceChartFatouProof.lean:203`), integrand
  `τ (R + Δf - n/(2τ))² K(x₀; ·)`, bound `limitRowTraceDefect`;
* (T-2-box) `Thm1569TensorChartBoxStatement` (`Thm1569TensorFatouProof.lean:260`), integrand
  `2τ |Ric + ∇²f - g/(2τ)|² K(x₀; ·)`, bound `thm1569RowTensorDefect`,

are "Bamler II Theorem 9.31 read on a chart box". The common machinery is proved here ONCE, for an
arbitrary row integrand family `G k t` (row `Z (φ k)`, chart time `t`, row time `T - -t`) and
chart factor `f t`:

* `limitRowChartBox_shared` (PROVED): the window `(a, 0)` of `Thm1569WindowSetting`, the glued
  maps `D` of the proved `limitRowSmoothConvergenceAlong'`, the per-slice weights of the proved
  (Sc-i-w) (`thm1569ChartSliceWeights_of_imageLocal` over the proved J686
  `riemannianChartJacobianImageLocal`), the per-slice push-forward bound, and a per-slice padding
  (`lintegral_add_pad_eq`) that makes the slice integrals of `Hₖ` EQUAL the row slice integrals,
  so that their measurability in `t` is that of the row side. Hypotheses: `G k t` eventually
  measurable, the row slice integrals eventually a.e.-measurable in `t`, and
  `G k t ∘ ψₖ → f t` pointwise along any glued maps (the `C²`-continuity input).
* `lintegral_Ioo_comp_sub_neg_le`, `lintegral_Ioo_comp_neg_le` (PROVED): the two time changes
  (translation `t ↦ T + t`, reflection `t ↦ -t`).

Each box is then the shared lemma plus two integrand-specific children:

* (2b-F-box) `limitRowTraceChartBox_of_shared` over (2b-box-c)
  `LimitRowTraceChartSliceConvStatement` (row trace value along `ψₖ` → chart trace value) and
  (2b-box-m) `LimitRowTraceRowMeasurabilityStatement` (row trace integrand measurable, slice
  integrals measurable in time, eventually);
* (T-2-box) `thm1569TensorChartBox_of_shared` over (T-2-box-c)
  `Thm1569ChartSliceFrameDefectConvStatement` (row frame defect along `ψₖ` → chart frame defect)
  and (T-2-box-m) `Thm1569RowTensorMeasurabilityStatement`.

No `hstar`, `NashRowOriginalRadius*`, `hessTensorAt`, unproved (g)-type Statement, SC, SC-a, FX,
WC1, WC2, PW-*, K′, D, D-K, K1, K1-a, `LemWeakBckwdsPseudo`, `CurvBall` lemma,
`Box216BridgeTransport`, `Thm1569TensorStatement`, `pointedNashBasicProperties_on_interval`,
`Thm1569PoleNashConvergenceStatement`, `Thm1569PoleTopSingularNullStatement`, CSR, `hDevWA`,
spine box, `d_s|ℛ = d_g` or time-shift invariance is used. The import of
`Thm1569TensorFatouProof` (host of the frozen (T-2-box)) brings `Box216BridgeTransport` in
transitively (via `Thm1569FourNoDevWA`); no constant of it is used, and the shared lemma and the
trace side use only modules outside that closure.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE

attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf

namespace RicciFlow.Bamler.Structure

/-! ## Generic measure-theoretic pieces -/

/-- **Padding a slice integral up to a bound.** If `0 < μ S < ∞` and `∫ H₀ dμ ≤ B`, adding
`((B - ∫ H₀) / μ S) 1_S` to `H₀` gives integral exactly `B`. -/
theorem lintegral_add_pad_eq {X : Type*} [MeasurableSpace X] {μ : Measure X} {S : Set X}
    (hS : MeasurableSet S) (h0 : μ S ≠ 0) (htop : μ S ≠ ⊤) {H₀ : X → ℝ≥0∞}
    (hH₀ : AEMeasurable H₀ μ) {B : ℝ≥0∞} (hle : ∫⁻ p, H₀ p ∂μ ≤ B) :
    ∫⁻ p, H₀ p + (B - ∫⁻ q, H₀ q ∂μ) / μ S * S.indicator 1 p ∂μ = B := by
  rw [lintegral_add_left' hH₀, lintegral_const_mul _ (measurable_one.indicator hS),
    lintegral_indicator_one hS, ENNReal.div_mul_cancel h0 htop, add_tsub_cancel_of_le hle]

/-- **Time translation.** `∫_a^b F(T + t) dt ≤ ∫_{T+a}^{T+b} F`. -/
theorem lintegral_Ioo_comp_sub_neg_le (F : ℝ → ℝ≥0∞) (T a b : ℝ) :
    ∫⁻ t in Ioo a b, F (T - -t) ≤ ∫⁻ r in Icc (T - -a) (T - -b), F r := by
  simp only [sub_neg_eq_add]
  rw [(measurePreserving_add_left volume T).setLIntegral_comp_emb
    (measurableEmbedding_addLeft T) F (Ioo a b), image_const_add_Ioo]
  exact lintegral_mono_set Ioo_subset_Icc_self

/-- **Time reflection.** `∫_a^b F(-t) dt ≤ ∫_{-b}^{-a} F`. -/
theorem lintegral_Ioo_comp_neg_le (F : ℝ → ℝ≥0∞) (a b : ℝ) :
    ∫⁻ t in Ioo a b, F (-t) ≤ ∫⁻ τ in Icc (-b) (-a), F τ := by
  rw [(Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_emb
    measurableEmbedding_neg F (Ioo a b), image_neg_eq_neg, neg_Ioo]
  exact lintegral_mono_set Ioo_subset_Icc_self

/-! ## The shared chart-box lemma -/

section Shared

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : MeasurableSpace X.M := borel _
private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : BorelSpace X.M := ⟨rfl⟩

/-- The row conjugate kernel measure `ν_{p, T; T + t}` at chart time `t` (row time `T - -t`). -/
def limitRowSliceMeasure {Y : ℝ} (X : LimitRow.{u} E Y) (t : ℝ) : Measure X.M :=
  conjugateKernelMeasure X.S.base.metric X.K X.T X.p (X.T - -t)

open scoped Classical in
/-- **The shared chart-box lemma (Theorem 9.31 on a chart box, generic integrand).** In the
setting of the two box statements, let `G k t` be a row integrand on `Z (φ k)` at chart time `t`
(row time `T - -t`) and `f t` a chart factor. If `G k t` is eventually measurable at each
`t ∈ (a, b)`, the row slice integrals `t ↦ ∫ G k t dν^k_{T + t}` are eventually
a.e.-measurable on `(a, b)`, and `G k t ∘ ψₖ → f t` pointwise along the chart slice maps
`ψₖ = thm1569ChartSliceMap D c _ k` of any glued maps `D` of Theorem 9.31 on the window `(a, 0)`,
then there is a comparison family `Hₖ` with `f t · K(x₀; ·) ≤ liminf Hₖ t` everywhere,
`Hₖ t` measurable, slice integrals measurable in `t`, and eventually
`∫_a^b ∫ Hₖ t dg_t dt ≤ ∫_a^b ∫ G k t dν^k_{T + t} dt`.

*Proof.* Window `(a, 0)` and tail `M` from `Thm1569WindowSetting`, `D` from the proved
`limitRowSmoothConvergenceAlong'`, per-slice weights `wₖᵗ → K(x₀; ·)` and push-forward bound
`ψₖ_*(wₖᵗ dg_t) ≤ ν^k_{T + t}` for `k ≥ N(t)` from the proved (Sc-i-w);
`H₀ = (G k t ∘ ψₖ) wₖᵗ` for `k ≥ N(t)` with `G k t` measurable, else `0`, so
`∫ H₀ dg_t ≤ ∫ G k t dν^k_{T+t}` for every `k`; pad `H₀` on a fixed relatively compact open
set (`lintegral_add_pad_eq`) to make the slice integral equal the row one, and set `Hₖ = 0` for
`k` below the measurability tail of the row slice integrals. -/
theorem limitRowChartBox_shared [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))}
    (hZ : IsLimitRowSlabLimit Z φ R C) (hW : Thm1569WindowSetting Z φ R C)
    {x₀ : R.flow.SpaceTime} (hx₀ : (x₀.time : ℝ) = 0) (c : R.flow.RegularChart) {a b : ℝ}
    (hab : a < b) (hb0 : b < 0) (habo : Icc a b ⊆ c.openTimes)
    (G : ∀ k, ℝ → (Z (φ k)).M → ℝ≥0∞) (f : ℝ → c.Carrier → ℝ≥0∞)
    (hGm : ∀ t ∈ Ioo a b, ∀ᶠ k in atTop, Measurable (G k t))
    (hBm : ∀ᶠ k in atTop, AEMeasurable
      (fun t => ∫⁻ x, G k t x ∂limitRowSliceMeasure (Z (φ k)) t) (volume.restrict (Ioo a b)))
    (hconv : ∀ (M : ℕ), (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
        (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat)
        (t : ℝ) (ht : t ∈ c.openTimes), t ∈ Ioo a b → ∀ p : c.Carrier,
          Tendsto (fun k => G k t (thm1569ChartSliceMap D c ht.1 k p)) atTop (𝓝 (f t p))) :
    ∃ H : ℕ → ℝ → c.Carrier → ℝ≥0∞,
      (∀ k, ∀ t ∈ Ioo a b,
        AEMeasurable (H k t) (riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric t))) ∧
      (∀ t (ht : t ∈ c.times), t ∈ Ioo a b → ∀ p,
        f t p * ENNReal.ofReal (thm1569ChartKernel R.flow x₀ c ht p) ≤
          liminf (fun k => H k t p) atTop) ∧
      (∀ k, AEMeasurable
        (fun t => ∫⁻ p, H k t p ∂(riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric t)))
        (volume.restrict (Ioo a b))) ∧
      ∀ᶠ k in atTop,
        ∫⁻ t in Ioo a b, ∫⁻ p, H k t p
            ∂(riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric t)) ≤
          ∫⁻ t in Ioo a b, ∫⁻ x, G k t x ∂limitRowSliceMeasure (Z (φ k)) t := by
  have := RicciFlow.Analysis.Heat.SmoothKernel.borelSpace_borelOf c.Carrier
  -- an empty chart: `H = 0`
  rcases isEmpty_or_nonempty c.Carrier with hE | ⟨⟨p₀⟩⟩
  · refine ⟨fun _ _ _ => 0, fun _ _ _ => aemeasurable_const, fun _ _ _ p => isEmptyElim p,
      fun _ => ?_, Eventually.of_forall fun _ => ?_⟩
    · simp only [lintegral_zero]
      exact aemeasurable_const
    · simp only [lintegral_zero, zero_le]
  -- the glued maps of Theorem 9.31 on the window `(a, 0)`
  have ha0 : a < 0 := hab.trans hb0
  obtain ⟨M, hlt, hS⟩ := hW a ha0
  have hI := hS.ordConnected_times
  have hIn := limitRowWindow_nontrivial ha0 hlt hS
  have hcompat := hS.regularPartsCompatible'
  obtain ⟨D⟩ := (limitRowSmoothConvergenceAlong'.{u} (E := E)).2 Y Z hlim φ R C hZ a M
    hlt hS hI hIn hcompat
  have hconvD := hconv M hlt hS hI hIn hcompat D.toMaps
  have hct : ∀ t ∈ Ioo a b, t ∈ c.openTimes := fun t ht => habo (Ioo_subset_Icc_self ht)
  -- per-slice weights and push-forward thresholds
  have hw : ∀ t (ht : t ∈ Ioo a b), ∃ w : ℕ → c.Carrier → ℝ≥0∞, (∀ k, Measurable (w k)) ∧
      (∀ p, Tendsto (fun k => w k p) atTop
        (𝓝 (ENNReal.ofReal (thm1569ChartKernel R.flow x₀ c (hct t ht).1 p)))) ∧
      ∃ N : ℕ, ∀ k, N ≤ k →
        Measure.map (thm1569ChartSliceMap D.toMaps c (hct t ht).1 k)
            ((riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric t)).withDensity (w k)) ≤
          limitRowSliceMeasure (Z (φ k)) t := by
    intro t ht
    obtain ⟨w, hwm, hwlim, hmap⟩ := thm1569ChartSliceWeights_of_imageLocal E
      (riemannianChartJacobianImageLocal E) Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat D.toMaps
      x₀ hx₀ c t (hct t ht) ⟨ht.1, ht.2.trans hb0⟩
    exact ⟨w, hwm, hwlim, eventually_atTop.1 hmap⟩
  choose! w hwm hwlim N hN using hw
  -- the padding set: interior of a compact neighbourhood of `p₀`
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin c.dim)) c.Carrier
  obtain ⟨K₀, hK₀c, hK₀n⟩ := exists_compact_mem_nhds p₀
  set S := interior K₀ with hSdef
  have hSm : MeasurableSet S := isOpen_interior.measurableSet
  have hS0 : ∀ t, riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric t) S ≠ 0 := by
    intro t
    have := riemannianVolumeMeasure_isOpenPosMeasure (I := 𝓡 c.dim) (M := c.Carrier)
      (c.metric t)
    exact (isOpen_interior.measure_pos _ ⟨p₀, mem_interior_iff_mem_nhds.2 hK₀n⟩).ne'
  have hStop : ∀ t, riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric t) S ≠ ⊤ := by
    intro t
    have := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := 𝓡 c.dim) (M := c.Carrier)
      (c.metric t)
    exact ((measure_mono interior_subset).trans_lt hK₀c.measure_lt_top).ne
  -- the unpadded comparison family
  set H₀ : ℕ → ℝ → c.Carrier → ℝ≥0∞ := fun k t p =>
    if ht : t ∈ Ioo a b then
      (if N t ≤ k ∧ Measurable (G k t) then
        G k t (thm1569ChartSliceMap D.toMaps c (hct t ht).1 k p) * w t k p else 0)
    else 0 with hH₀def
  have hH₀m : ∀ k, ∀ t ∈ Ioo a b, Measurable (H₀ k t) := by
    intro k t ht
    simp only [hH₀def, dite_eq_left ht]
    split_ifs with hk
    · exact (hk.2.comp (measurable_thm1569ChartSliceMap D.toMaps c (hct t ht).1 k)).mul
        (hwm t ht k)
    · exact measurable_const
  have hH₀le : ∀ k, ∀ t ∈ Ioo a b,
      ∫⁻ p, H₀ k t p ∂(riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric t)) ≤
        ∫⁻ x, G k t x ∂limitRowSliceMeasure (Z (φ k)) t := by
    intro k t ht
    simp only [hH₀def, dite_eq_left ht]
    split_ifs with hk
    · exact lintegral_comp_mul_le_of_map_withDensity_le
        (measurable_thm1569ChartSliceMap D.toMaps c (hct t ht).1 k) (hwm t ht k) hk.2
        (hN t ht k hk.1)
    · simp only [lintegral_zero, zero_le]
  -- the measurability tail of the row slice integrals
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.1 hBm
  set B : ℕ → ℝ → ℝ≥0∞ := fun k t => ∫⁻ x, G k t x ∂limitRowSliceMeasure (Z (φ k)) t
    with hBdef
  refine ⟨fun k t p => if K₁ ≤ k then H₀ k t p +
      (B k t - ∫⁻ q, H₀ k t q ∂(riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric t))) /
        riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric t) S * S.indicator 1 p
    else 0, ?_, ?_, ?_, ?_⟩
  · -- slice measurability
    intro k t ht
    by_cases hk : K₁ ≤ k
    · simp only [ite_eq_left hk]
      exact ((hH₀m k t ht).add
        (measurable_const.mul (measurable_one.indicator hSm))).aemeasurable
    · simp only [ite_eq_right hk]
      exact aemeasurable_const
  · -- the liminf bound
    intro t htc ht p
    have hev : ∀ᶠ k in atTop, G k t (thm1569ChartSliceMap D.toMaps c (hct t ht).1 k p) *
        w t k p ≤ if K₁ ≤ k then H₀ k t p +
          (B k t - ∫⁻ q, H₀ k t q
            ∂(riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric t))) /
            riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric t) S * S.indicator 1 p
          else 0 := by
      filter_upwards [hGm t ht, eventually_ge_atTop K₁, eventually_ge_atTop (N t)]
        with k hGk hk1 hkN
      rw [ite_eq_left hk1]
      refine le_trans (le_of_eq ?_) le_self_add
      simp only [hH₀def, dite_eq_left ht, ite_eq_left (And.intro hkN hGk)]
    calc f t p * ENNReal.ofReal (thm1569ChartKernel R.flow x₀ c htc p)
        ≤ liminf (fun k => G k t (thm1569ChartSliceMap D.toMaps c (hct t ht).1 k p) *
            w t k p) atTop :=
          ENNReal.mul_le_liminf_mul_of_tendsto (hconvD t (hct t ht) ht p) (hwlim t ht p)
            ENNReal.ofReal_ne_top
      _ ≤ _ := liminf_le_liminf hev
  · -- time measurability: the slice integrals are the row ones
    intro k
    by_cases hk : K₁ ≤ k
    · refine (hK₁ k hk).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      simp only [ite_eq_left hk]
      exact (lintegral_add_pad_eq hSm (hS0 t) (hStop t) (hH₀m k t ht).aemeasurable
        (hH₀le k t ht)).symm
    · simp only [ite_eq_right hk, lintegral_zero]
      exact aemeasurable_const
  · -- the box bound
    filter_upwards [eventually_ge_atTop K₁] with k hk
    refine le_of_eq (setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_)
    simp only [ite_eq_left hk]
    exact lintegral_add_pad_eq hSm (hS0 t) (hStop t) (hH₀m k t ht).aemeasurable (hH₀le k t ht)

/-! ## (2b-F-box): the trace integrand -/

/-- The row trace value `R + Δf` at row time `T - τ`, `f = kernelPotential` of the row kernel at
the pole. -/
def limitRowTraceValue {Y : ℝ} (X : LimitRow.{u} E Y) (τ : ℝ) (x : X.M) : ℝ :=
  metricScalarAt (X.S.base.metric (X.T - τ)) x +
    laplacian (LeviCivita (X.S.base.metric (X.T - τ))) (X.S.base.metric (X.T - τ))
      (kernelPotential X.S.base.metric X.K (X.T - τ) X.T X.p) x

/-- The row trace integrand `τ (R + Δf - n/(2τ))²` at chart time `t`, `τ = -t` (row time
`T - -t`). -/
def limitRowTraceSliceIntegrand {Y : ℝ} (X : LimitRow.{u} E Y) (t : ℝ) (x : X.M) : ℝ≥0∞ :=
  ENNReal.ofReal (-t * (limitRowTraceValue X (-t) x - (Module.finrank ℝ E : ℝ) / (2 * -t)) ^ 2)

open scoped Classical in
/-- The chart trace factor `τ (R + Δf - n/(2τ))²` at `c(p, t)`, `τ = -t` (`0` off the chart
times), so that `limitChartTraceIntegrand = factor · K(x₀; ·)`. -/
def limitChartTraceFactor {I : Set ℝ} (F : MetricFlow.{u} I) (n : ℕ) (x₀ : F.SpaceTime)
    (c : F.RegularChart) (t : ℝ) (p : c.Carrier) : ℝ≥0∞ :=
  if ht : t ∈ c.times then
    ENNReal.ofReal (-t * (limitChartTraceValue F n x₀ c ht p - (n : ℝ) / (2 * -t)) ^ 2)
  else 0

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem limitChartTraceIntegrand_eq_factor_mul {I : Set ℝ} (F : MetricFlow.{u} I) (n : ℕ)
    (x₀ : F.SpaceTime) (c : F.RegularChart) {t : ℝ} (ht : t ∈ c.times) (ht0 : t ≤ 0)
    (p : c.Carrier) :
    limitChartTraceIntegrand F n x₀ c t p =
      limitChartTraceFactor F n x₀ c t p * ENNReal.ofReal (thm1569ChartKernel F x₀ c ht p) := by
  simp only [limitChartTraceIntegrand, limitChartTraceFactor, dite_eq_left ht]
  rw [← ENNReal.ofReal_mul (mul_nonneg (neg_nonneg.2 ht0) (sq_nonneg _)), mul_assoc]

/-- The time change for the trace defect: `∫_a^b ∫ τ(R + Δf - n/2τ)² dν_{T + t} dt` is at most
the row trace defect on `[T + a, T + b]`. -/
theorem lintegral_limitRowTraceSliceIntegrand_le {Y : ℝ} (X : LimitRow.{u} E Y) (a b : ℝ) :
    ∫⁻ t in Ioo a b, ∫⁻ x, limitRowTraceSliceIntegrand X t x ∂limitRowSliceMeasure X t ≤
      limitRowTraceDefect X (-b) (-a) := by
  refine le_trans (le_of_eq ?_) (lintegral_Ioo_comp_sub_neg_le (fun r => ∫⁻ x,
    ENNReal.ofReal ((X.T - r) * (metricScalarAt (X.S.base.metric r) x +
      laplacian (LeviCivita (X.S.base.metric r)) (X.S.base.metric r)
        (kernelPotential X.S.base.metric X.K r X.T X.p) x -
      (Module.finrank ℝ E : ℝ) / (2 * (X.T - r))) ^ 2)
    ∂conjugateKernelMeasure X.S.base.metric X.K X.T X.p r) X.T a b)
  refine setLIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
  simp only [sub_sub_cancel]
  rfl

variable (E) in
/-- **(2b-box-c) The row trace value converges along the chart slice maps** (`C²`-jet
continuity). For glued maps `D` of Theorem 9.31 on a window `(a, 0)`, a regular chart `c`, a
relatively open chart time `s ∈ (a, 0)` and every chart point `p`,
`(R + Δfₖ)(ψₖ p) → (R + Δf)(p)`, `fₖ = kernelPotential` of the row at `T_k + s`,
`f = thm1569Potential` at `x₀`, `ψₖ = thm1569ChartSliceMap D c hs k`.

*Source:* Bamler II Theorem 9.31 (a), Theorem 9.12(f); Bamler III `Cor_RRstar_RR` (l.5264).
*Why true.* As the closed (Sc-i-c) `thm1569ChartSliceBracket` (J670 (c12) jets + (c3)
`Thm1569ChartSlicePotentialC2Statement`): near `p`, `ψₖ` is eventually an isometry
`(N, ψₖ^* gₖ) → (Mₖ, gₖ)` with `ψₖ^* gₖ → g_s` and `fₖ ∘ ψₖ → f(·, s)` in `C²`; `R + Δf` is a
continuous function of the `2`-jets of `(g, f)` in coordinates and isometry invariant.
*Model:* Gaussian limit: both values `n/(2τ)`. *Size:* 60–120 (the bracket proof minus the
gradient and potential terms). -/
def LimitRowTraceChartSliceConvStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
        (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat),
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 →
      ∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.openTimes), s ∈ Ioo a 0 →
        ∀ p : c.Carrier,
          Tendsto (fun k => limitRowTraceValue (Z (φ k)) (-s)
              (thm1569ChartSliceMap D c hs.1 k p)) atTop
            (𝓝 (limitChartTraceValue R.flow (Module.finrank ℝ E) x₀ c hs.1 p))

variable (E) in
/-- **(2b-box-m) Row measurability of the trace integrand.** For limit rows with tolerances
`→ 0` and `a < b < 0`, eventually the row trace integrand at every chart time `t ∈ (a, b)` is
measurable and the slice integrals `t ↦ ∫ τ(R + Δf - n/2τ)² dν_{T + t}` are a.e.-measurable
on `(a, b)`.
*Why true.* Eventually `[T + a, T]` lies in the row time interval (`thm1569_eventually_slab`,
tolerances `→ 0`); on `[T + a, T + b]`, `b < 0`, the row is a smooth Ricci flow on the closed
manifold and `K(p, T; ·, ·)` is smooth and positive, so the integrand is jointly continuous in
`(t, x)` and `ν_{T + t} = K dg_{T + t}`; hence the slice integral is continuous in `t`.
*Size:* 60–120 (as (Sc-2a1-ii) `thm1569RowBracketIntegrable`, plus continuity in time). -/
def LimitRowTraceRowMeasurabilityStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (X : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    ∀ (a b : ℝ), a < b → b < 0 → ∀ᶠ k in atTop,
      (∀ t ∈ Ioo a b, Measurable (limitRowTraceSliceIntegrand (X k) t)) ∧
      AEMeasurable (fun t => ∫⁻ x, limitRowTraceSliceIntegrand (X k) t x
        ∂limitRowSliceMeasure (X k) t) (volume.restrict (Ioo a b))

/-- **(2b-F-box) `LimitRowTraceChartBoxStatement` over the shared lemma, (2b-box-c) and
(2b-box-m).** `G k t = limitRowTraceSliceIntegrand`, `f = limitChartTraceFactor`; the row slice
integrals are bounded by the trace defect through the time translation. -/
theorem limitRowTraceChartBox_of_shared (hconv : LimitRowTraceChartSliceConvStatement.{u} E)
    (hrow : LimitRowTraceRowMeasurabilityStatement.{u} E) :
    LimitRowTraceChartBoxStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ hW x₀ hx₀ c a b hab hb0 habo
  have hm := hrow Y (fun k => Z (φ k)) (hlim.comp hZ.1.tendsto_atTop) a b hab hb0
  obtain ⟨H, hHm, hHle, hGm, hHint⟩ := limitRowChartBox_shared hlim hZ hW hx₀ c hab hb0 habo
    (fun k t => limitRowTraceSliceIntegrand (Z (φ k)) t)
    (limitChartTraceFactor R.flow (Module.finrank ℝ E) x₀ c)
    (fun t ht => hm.mono fun k hk => hk.1 t ht) (hm.mono fun k hk => hk.2)
    (fun M hlt hS hI hIn hcompat D t ht htab p => by
      have h := hconv Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat D x₀ hx₀ c t ht
        ⟨htab.1, htab.2.trans hb0⟩ p
      simp only [limitChartTraceFactor, dite_eq_left ht.1]
      exact ENNReal.tendsto_ofReal
        (tendsto_const_nhds.mul ((h.sub tendsto_const_nhds).pow 2)))
  refine ⟨H, hHm, fun t ht => Eventually.of_forall fun p => ?_, hGm,
    hHint.mono fun k hk => hk.trans (lintegral_limitRowTraceSliceIntegrand_le _ a b)⟩
  have htc := (habo (Ioo_subset_Icc_self ht)).1
  rw [limitChartTraceIntegrand_eq_factor_mul R.flow _ x₀ c htc (ht.2.trans hb0).le]
  exact hHle t htc ht p

/-! ## (T-2-box): the tensor integrand -/

/-- The row tensor integrand `2τ |Ric + ∇²f - g/(2τ)|²` (frame defect) at chart time `t`,
`τ = -t` (row time `T - -t`). -/
def thm1569RowTensorSliceIntegrand {Y : ℝ} (X : LimitRow.{u} E Y) (t : ℝ) (x : X.M) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * -t) *
    thm1569FrameDefect (X.S.base.metric (X.T - -t))
      (kernelPotential X.S.base.metric X.K (X.T - -t) X.T X.p) (1 / (2 * -t)) x

open scoped Classical in
/-- The chart tensor factor `2τ |Ric + ∇²f - g/(2τ)|²` at `c(p, t)`, `τ = 𝔱(x₀) - t` (`0` off
the chart times), so that `thm1569ChartTensorIntegrand = factor · K(x₀; ·)`. -/
def thm1569ChartTensorFactor {I : Set ℝ} (F : MetricFlow.{u} I) (n : ℕ) (x₀ : F.SpaceTime)
    (c : F.RegularChart) (t : ℝ) (p : c.Carrier) : ℝ≥0∞ :=
  if ht : t ∈ c.times then
    ENNReal.ofReal (2 * ((x₀.time : ℝ) - t)) *
      thm1569FrameDefect (c.metric t)
        (fun q => thm1569Potential F n x₀ (c.toSpaceTime (q, ⟨t, ht⟩)))
        (1 / (2 * ((x₀.time : ℝ) - t))) p
  else 0

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem thm1569ChartTensorIntegrand_eq_factor_mul {I : Set ℝ} (F : MetricFlow.{u} I) (n : ℕ)
    (x₀ : F.SpaceTime) (c : F.RegularChart) {t : ℝ} (ht : t ∈ c.times) (p : c.Carrier) :
    thm1569ChartTensorIntegrand F n x₀ c t p =
      thm1569ChartTensorFactor F n x₀ c t p *
        ENNReal.ofReal (thm1569ChartKernel F x₀ c ht p) := by
  simp only [thm1569ChartTensorIntegrand, thm1569ChartTensorFactor, dite_eq_left ht]

/-- The time change for the tensor defect: `∫_a^b ∫ 2τ |Ric + ∇²f - g/2τ|² dν_{T + t} dt` is at
most the row band defect on `[-b, -a]`. -/
theorem lintegral_thm1569RowTensorSliceIntegrand_le {Y : ℝ} (X : LimitRow.{u} E Y) (a b : ℝ) :
    ∫⁻ t in Ioo a b, ∫⁻ x, thm1569RowTensorSliceIntegrand X t x ∂limitRowSliceMeasure X t ≤
      thm1569RowTensorDefect X (-b) (-a) :=
  lintegral_Ioo_comp_neg_le (fun τ => ∫⁻ x, ENNReal.ofReal (2 * τ) *
      thm1569FrameDefect (X.S.base.metric (X.T - τ))
        (kernelPotential X.S.base.metric X.K (X.T - τ) X.T X.p) (1 / (2 * τ)) x
    ∂conjugateKernelMeasure X.S.base.metric X.K X.T X.p (X.T - τ)) a b

variable (E) in
/-- **(T-2-box-c) The row frame defect converges along the chart slice maps** (`C²`-jet
continuity). For glued maps `D` of Theorem 9.31 on a window `(a, 0)`, a regular chart `c`, a
relatively open chart time `s ∈ (a, 0)` and every chart point `p`, the frame defect of
`Ric + ∇²fₖ - g/(2τ)` at `ψₖ p` (row time `T_k + s`, `τ = -s`) tends to the frame defect of
`Ric + ∇²f - g/(2τ)` at `p` (`f = thm1569Potential`, `τ = 𝔱(x₀) - s`).

*Source:* Bamler II Theorem 9.31 (a), Theorem 9.12(f); Bamler III `Cor_RRstar_RR` (l.5264).
*Why true.* As the closed (Sc-i-c): `ψₖ` is eventually an isometry near `p` onto its image with
`ψₖ^* gₖ → g_s` and `fₖ ∘ ψₖ → f(·, s)` in `C²`; the frame defect is `ofReal |A|²_g`
(`thm1569FrameDefect_eq_ofReal_frameNormSq`), `A = Ric + ∇²f - g/(2τ)`, which in coordinates is
a continuous function of the `2`-jets of `(g, f)` and `g⁻¹`, and is isometry invariant.
*Model:* Gaussian limit: both defects `0`. *Size:* 100–160 (shares the (c12) jets). -/
def Thm1569ChartSliceFrameDefectConvStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
        (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat),
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 →
      ∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.openTimes), s ∈ Ioo a 0 →
        ∀ p : c.Carrier,
          Tendsto (fun k => thm1569FrameDefect ((Z (φ k)).S.base.metric ((Z (φ k)).T - -s))
              (kernelPotential (Z (φ k)).S.base.metric (Z (φ k)).K ((Z (φ k)).T - -s)
                (Z (φ k)).T (Z (φ k)).p) (1 / (2 * -s))
              (thm1569ChartSliceMap D c hs.1 k p)) atTop
            (𝓝 (thm1569FrameDefect (c.metric s)
              (fun q => thm1569Potential R.flow (Module.finrank ℝ E) x₀
                (c.toSpaceTime (q, ⟨s, hs.1⟩)))
              (1 / (2 * ((x₀.time : ℝ) - s))) p))

variable (E) in
/-- **(T-2-box-m) Row measurability of the tensor integrand.** For limit rows with tolerances
`→ 0` and `a < b < 0`, eventually the row tensor integrand at every chart time `t ∈ (a, b)` is
measurable and the slice integrals `t ↦ ∫ 2τ |Ric + ∇²f - g/2τ|² dν_{T + t}` are
a.e.-measurable on `(a, b)`.
*Why true.* As (2b-box-m): eventually `[T + a, T]` lies in the row time interval; there the
frame defect is `ofReal |Ric + ∇²f - g/(2τ)|²_g` of a smooth potential
(`thm1569FrameDefect_eq_ofReal_frameNormSq`), jointly continuous in `(t, x)` on the closed
manifold, and `ν_{T + t} = K dg_{T + t}` with `K` smooth; so the slice integral is continuous
in `t`. *Size:* 60–120. -/
def Thm1569RowTensorMeasurabilityStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (X : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    ∀ (a b : ℝ), a < b → b < 0 → ∀ᶠ k in atTop,
      (∀ t ∈ Ioo a b, Measurable (thm1569RowTensorSliceIntegrand (X k) t)) ∧
      AEMeasurable (fun t => ∫⁻ x, thm1569RowTensorSliceIntegrand (X k) t x
        ∂limitRowSliceMeasure (X k) t) (volume.restrict (Ioo a b))

/-- **(T-2-box) `Thm1569TensorChartBoxStatement` over the shared lemma, (T-2-box-c) and
(T-2-box-m).** `G k t = thm1569RowTensorSliceIntegrand`, `f = thm1569ChartTensorFactor`; the row
slice integrals are bounded by the band defect through the time reflection. -/
theorem thm1569TensorChartBox_of_shared
    (hconv : Thm1569ChartSliceFrameDefectConvStatement.{u} E)
    (hrow : Thm1569RowTensorMeasurabilityStatement.{u} E) :
    Thm1569TensorChartBoxStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ hW x₀ hx₀ c a b hab hb0 habo
  have hm := hrow Y (fun k => Z (φ k)) (hlim.comp hZ.1.tendsto_atTop) a b hab hb0
  obtain ⟨H, hHm, hHle, hGm, hHint⟩ := limitRowChartBox_shared hlim hZ hW hx₀ c hab hb0 habo
    (fun k t => thm1569RowTensorSliceIntegrand (Z (φ k)) t)
    (thm1569ChartTensorFactor R.flow (Module.finrank ℝ E) x₀ c)
    (fun t ht => hm.mono fun k hk => hk.1 t ht) (hm.mono fun k hk => hk.2)
    (fun M hlt hS hI hIn hcompat D t ht htab p => by
      have h := hconv Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat D x₀ hx₀ c t ht
        ⟨htab.1, htab.2.trans hb0⟩ p
      simp only [thm1569ChartTensorFactor, dite_eq_left ht.1, thm1569RowTensorSliceIntegrand,
        hx₀, zero_sub]
      simp only [hx₀, zero_sub] at h
      exact ENNReal.Tendsto.const_mul h (Or.inr ENNReal.ofReal_ne_top))
  refine ⟨H, hHm, fun t ht => Eventually.of_forall fun p => ?_, hGm,
    hHint.mono fun k hk => hk.trans (lintegral_thm1569RowTensorSliceIntegrand_le _ a b)⟩
  have htc := (habo (Ioo_subset_Icc_self ht)).1
  rw [thm1569ChartTensorIntegrand_eq_factor_mul R.flow _ x₀ c htc]
  exact hHle t htc ht p

/-! ## Consumers -/

/-- **(G-b) `WeakBckwdsDevSlabPotentialSelfSimilarStatement` over (2b-box-c), (2b-box-m) and
(2b-C)** (hDevWA side; no CSR): J700's `weakBckwdsDevSlabPotentialSelfSimilar_of_traceBox` with
(2b-F-box) closed by `limitRowTraceChartBox_of_shared`. -/
theorem weakBckwdsDevSlabPotentialSelfSimilar_of_sharedBox
    (hconv : LimitRowTraceChartSliceConvStatement.{u} E)
    (hrow : LimitRowTraceRowMeasurabilityStatement.{u} E)
    (hcont : LimitChartTraceTimeContinuityStatement.{u}) :
    WeakBckwdsDevSlabPotentialSelfSimilarStatement.{u} E :=
  weakBckwdsDevSlabPotentialSelfSimilar_of_traceBox (limitRowTraceChartBox_of_shared hconv hrow)
    hcont

/-- **(T-2) `Thm1569TensorLimitPassageStatement` over (T-2-box-c), (T-2-box-m) and (T-2-C)**
(box 2.18 `hT`, hDevWA-free route): J711's `thm1569TensorLimitPassage_of_box` with (T-2-box)
closed by `thm1569TensorChartBox_of_shared`. -/
theorem thm1569TensorLimitPassage_of_sharedBox
    (hconv : Thm1569ChartSliceFrameDefectConvStatement.{u} E)
    (hrow : Thm1569RowTensorMeasurabilityStatement.{u} E)
    (hcont : Thm1569ChartFrameDefectTimeContinuityStatement.{u}) :
    Thm1569TensorLimitPassageStatement.{u} E :=
  thm1569TensorLimitPassage_of_box (thm1569TensorChartBox_of_shared hconv hrow) hcont

end Shared

end RicciFlow.Bamler.Structure
