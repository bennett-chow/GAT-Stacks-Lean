/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.FrameDefectChartC2Tendsto
import RicciFlow.Bamler.Structure.Thm1569TranslationLawLimitRoute
import RicciFlow.Bamler.Structure.Thm1569TransportFieldLeaves

/-! # Theorem 15.69 at `Δ = 4` over the limit route for (15.71) (J752)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69
(`Thm_limit_from_selfsimilar`, l.5581), (15.71) by the limit-level route of
`Thm1569TranslationLawLimitRoute.lean` (J744; note `the project notes`).

## Task 1: the top closer, `hK` under the statement's own CSR

`thm1569Kernel_of_limitRoute` needs `CSR(finrank E, 4)`. Inside `Thm1569Statement E n 4`,
`intro _ hn hΔ` gives `CSR(n, 4)` and `finrank E = n`, hence `CSR(finrank E, 4)` (`hn ▸ hΔ`);
it is lowered to `Δ = 3` for `hA`, `hS` and (T-1) as in J697's
`thm1569'_of_tensorChildren_internalCSR`. `hT` is built inside from the proved
`thm1569Tensor_of_csrThreeAt_children` over (T-1a) (`thm1569RowTensorBand`, proved) and (T-2)
(over (T-c1), J738); `hV` from J732's proved `thm1569EndpointLimit'_closed`.

* `thm1569'_four_limitRoute`: Theorem 15.69 at `Δ = 4` over (T-1a), (T-2), (K-W-T), (L-mass),
  (L-conc), `hP` (no CSR binder; (K-W-D) is the proved `thm1569TransportedValueDeriv`).
* `thm1569_four_coneALE_limitRoute`: box 2.18 binder shape, over (T-c1), (T-G-E) [J743],
  (L-mass), (L-conc), `hP`.

## Task 2: (L-conc) split

`thm1569LimitDefectMassConc_of_children`: (L-conc) over
* (Lc-Λ) `Thm1569LimitDefectContinuousAtStatement`: `Λ` is continuous at `p₁`;
* (Lc-K) `Thm1569LimitKernelSliceStatement`: `q ↦ K(x₀; c₁(q, s₁))` is continuous at `p₁`
  and positive there. PROVED (`thm1569LimitKernelSlice`), so (L-conc) rests on (Lc-Λ) alone:
  `thm1569LimitDefectMassConc_of_continuousAt`.
The glue: if `Λ(p₁) ≠ 0`, `|Λ| K > c > 0` on an open `U ∋ p₁`, and `g_{s₁}`-volume is positive
on nonempty open sets (`riemannianVolumeMeasure_isOpenPosMeasure`), so the lower integral is
`≥ c · vol(U) > 0`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

section Generic

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Task 1: the closer -/

/-- **Theorem 15.69 at `Δ = 4` over (T-1a), (T-2), (K-W-T), (L-mass), (L-conc), `hP`**: `hK` is
`thm1569Kernel_of_limitRoute` at the statement's own `CSR(finrank E, 4)`; `hA`, `hS`, `hT` as in
`thm1569'_of_tensorChildren_internalCSR` at its `Δ = 3` lowering; `hV` from the proved
`thm1569EndpointLimit'_closed`. -/
theorem thm1569'_four_limitRoute {n : ℕ}
    (hband : Thm1569RowTensorBandStatement.{u} E)
    (hpass : Thm1569TensorLimitPassageStatement.{u} E)
    (hKT : Thm1569ReproducedTransportExistsStatement.{u} E)
    (hm : Thm1569LimitDefectMassZeroStatement.{u} E)
    (hc : Thm1569LimitDefectMassConcStatement.{u} E)
    (hP : Thm1569StructureStatement.{u} E n 4) :
    Thm1569Statement.{u} E n 4 := by
  intro _ hn hΔ
  have hcsr4 : CanonicalSplittingRegularity.{u} (Module.finrank ℝ E) 4 := hn ▸ hΔ
  have hcsr3 : CanonicalSplittingRegularity.{u} (Module.finrank ℝ E) 3 :=
    hcsr4.mono_delta (by norm_num)
  exact thm1569'_of_children (thm1569SelfsimilarConstant_of_csrThreeAt E hcsr3)
    (thm1569Tensor_of_csrThreeAt_children E hcsr3 hband hpass)
    (thm1569Scalar_of_csrThreeAt E hcsr3)
    (thm1569Kernel_of_limitRoute hKT thm1569TransportedValueDeriv hm hc hcsr4)
    (thm1569Completeness'_four_of_endpointLimit E thm1569EndpointLimit'_closed) hP hn hΔ

end Generic

/-- **Theorem 15.69 at `Δ = 4` in every dimension over (T-c1), (T-G-E), (L-mass), (L-conc), `hP`**
(box 2.18 binder shape; no CSR binder, no `hK` binder, no `hDevWA`). (T-1a) is the proved
`thm1569RowTensorBand`; (T-2) is `thm1569TensorLimitPassage_of_frameC1` (J738); (K-W-T) is
`thm1569ReproducedTransportExists_of_characteristic` (J728) over the generic (T-G-E). -/
theorem thm1569_four_coneALE_limitRoute
    (hc1 : FrameDefectJetNaturalityStatement.{0, 0})
    (hE : TimeDepTransportCharacteristicStatement.{0})
    (hmass : ∀ (n : ℕ) [NeZero n],
      Thm1569LimitDefectMassZeroStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hconc : ∀ (n : ℕ) [NeZero n],
      Thm1569LimitDefectMassConcStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hP : ∀ (n : ℕ) [NeZero n], Thm1569StructureStatement.{0} (EuclideanSpace ℝ (Fin n)) n 4) :
    ∀ (n : ℕ) [NeZero n], Thm1569Statement.{0, 0} (EuclideanSpace ℝ (Fin n)) n 4 :=
  fun n _ => thm1569'_four_limitRoute (thm1569RowTensorBand _)
    (thm1569TensorLimitPassage_of_frameC1 hc1 hc1)
    (thm1569ReproducedTransportExists_of_characteristic hE) (hmass n) (hconc n) (hP n)

/-! ## Task 2: (L-conc) over two children -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child (Lc-Λ): the limit translation defect is continuous at `p₁`.** Setting of
`Thm1569LimitDefectMassConcStatement` (without its mass hypothesis).

*Why true.* `Λ(q) = (𝔱(x₀) - s₁) (∂_σ u''^∞(c₁(q, σ))|_{s₁} - ⟨∇f, ∇u''^∞⟩(c₁(q, s₁))) +
(𝔱(x₀) - s₀) ∂_h u''^∞_h(c₁(q, s₁))|_{s₀}`. On `ℛ`, `u''^∞ = u''^∞_{s₀}` is a heat flow, jointly
smooth in chart coordinates; `f` is smooth before `𝔱(x₀)` (kernel jointly smooth and positive);
`h ↦ u''^∞_h` is the heat flow of `W_h`, and `∂_h u''^∞_h|_{s₀}` is the heat flow of
`∂_h W_h|_{s₀} = ⟨∇f, ∇v⟩` (`Thm1569IsTransport`, compactly supported), so it is smooth on
`ℛ_{(s₀, 0)}` and in particular continuous on the `s₁`-slice. The `σ`-derivative of a jointly
smooth function is jointly continuous (`fderiv_fst`). Est. 150-250 (the `h`-derivative of the
reproduced value is the substantial part). -/
def Thm1569LimitDefectContinuousAtStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow (Module.finrank ℝ E) x₀ →
        Thm1569ScalarEq R.flow (Module.finrank ℝ E) x₀ W →
        ∀ (c₁ c₀ : R.flow.RegularChart) (s₁ s₀ : ℝ) (h₁ : s₁ ∈ interior c₁.times)
          (h₀ : s₀ ∈ interior c₀.times), s₀ < s₁ → s₁ < x₀.time → ∀ p₁ : c₁.Carrier,
          ∀ v : c₀.Carrier → ℝ, ContMDiff (𝓡 c₀.dim) 𝓘(ℝ, ℝ) ∞ v → HasCompactSupport v →
          ∀ Wt : ℝ → c₀.Carrier → ℝ,
            Thm1569IsTransport R.flow (Module.finrank ℝ E) x₀ c₀ s₀ v Wt →
            ContinuousAt (thm1569LimitTranslationDefect R.flow (Module.finrank ℝ E) x₀ c₁ c₀
              s₁ s₀ (interior_subset h₁) (interior_subset h₀) v Wt) p₁

/-- **Child (Lc-K): the kernel factor on the chart slice is continuous and positive.** For the
limit pair over `(-∞, 0]`, a regular chart `c₁`, `s₁ ∈ interior c₁.times` with `s₁ < 𝔱(x₀)`:
`q ↦ K(x₀; c₁(q, s₁))` is continuous at `p₁` and positive there.

*Why true.* `K(x₀; ·)` is a conjugate heat flow on `ℛ` before `𝔱(x₀)`, smooth in chart
coordinates (chart condition (5), as in `contMDiffOn_chartValue_kernel_chartPoint` with the
roles of the points exchanged), and positive (`MetricFlowPair.regularPartHeatKernel_pos`).
Est. 40-80. -/
def Thm1569LimitKernelSliceStatement : Prop :=
  ∀ (R : MetricFlowPair.{u} (Iic (0 : ℝ))), R.times = Iic 0 →
    ∀ (x₀ : R.flow.SpaceTime) (c₁ : R.flow.RegularChart) (s₁ : ℝ),
      s₁ ∈ interior c₁.times → s₁ < x₀.time → ∀ p₁ : c₁.Carrier,
      ContinuousAt (c₁.chartValue (R.flow.regularPartHeatKernel x₀) s₁) p₁ ∧
        0 < c₁.chartValue (R.flow.regularPartHeatKernel x₀) s₁ p₁

/-- **(L-conc) over (Lc-Λ) and (Lc-K).** If `Λ(p₁) ≠ 0`, then `|Λ| K > c := |Λ(p₁)| K(p₁) / 2`
on an open `U ∋ p₁`, and `∫⁻ ofReal(|Λ| K) ≥ ofReal c · vol_{g_{s₁}}(U) > 0`. -/
theorem thm1569LimitDefectMassConc_of_children
    (hΛ : Thm1569LimitDefectContinuousAtStatement.{u} E)
    (hK : Thm1569LimitKernelSliceStatement.{u}) :
    Thm1569LimitDefectMassConcStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc c₁ c₀ s₁ s₀ h₁ h₀ h01 h1x p₁ v hv hvc
    Wt hWt hmass
  by_contra hne
  have hΛc := hΛ Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc c₁ c₀ s₁ s₀ h₁ h₀ h01 h1x p₁ v hv
    hvc Wt hWt
  obtain ⟨hKc, hKp⟩ := hK R hZ.2.1 x₀ c₁ s₁ h₁ h1x p₁
  set Λ := thm1569LimitTranslationDefect R.flow (Module.finrank ℝ E) x₀ c₁ c₀ s₁ s₀
    (interior_subset h₁) (interior_subset h₀) v Wt with hΛdef
  set k := c₁.chartValue (R.flow.regularPartHeatKernel x₀) s₁ with hkdef
  have hcont : ContinuousAt (fun q => |Λ q| * k q) p₁ := hΛc.abs.mul hKc
  have hpos : 0 < |Λ p₁| * k p₁ := mul_pos (abs_pos.2 hne) hKp
  have hc : 0 < |Λ p₁| * k p₁ / 2 := half_pos hpos
  have hev : ∀ᶠ q in 𝓝 p₁, |Λ p₁| * k p₁ / 2 < |Λ q| * k q :=
    hcont.eventually (lt_mem_nhds (half_lt_self hpos))
  obtain ⟨U, hUsub, hUo, hpU⟩ := mem_nhds_iff.1 hev
  have : BorelSpace c₁.Carrier := borelSpace_borelOf c₁.Carrier
  let μ := riemannianVolumeMeasure (𝓡 c₁.dim) c₁.Carrier (c₁.metric s₁)
  have : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure (c₁.metric s₁)
  have hμU : 0 < μ U := hUo.measure_pos μ ⟨p₁, hpU⟩
  have hle : ENNReal.ofReal (|Λ p₁| * k p₁ / 2) * μ U ≤
      ∫⁻ q, ENNReal.ofReal (|Λ q| * k q) ∂μ := by
    rw [← lintegral_indicator_const hUo.measurableSet]
    refine lintegral_mono fun q => ?_
    by_cases hq : q ∈ U
    · rw [indicator_of_mem hq]
      exact ENNReal.ofReal_le_ofReal (hUsub hq).le
    · rw [indicator_of_notMem hq]
      exact zero_le
  have hlpos : 0 < ENNReal.ofReal (|Λ p₁| * k p₁ / 2) * μ U :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.2 hc).ne' hμU.ne'
  have h0 : ∫⁻ q, ENNReal.ofReal (|Λ q| * k q) ∂μ = 0 := hmass
  rw [h0] at hle
  exact absurd (lt_of_lt_of_le hlpos hle) (lt_irrefl 0)

/-- **(Lc-K), proved**: continuity from the joint smoothness of the chart kernel
(`contMDiffOn_regularPartHeatKernel`, open time set `{s ∈ c₁.openTimes, s < 𝔱(x₀)}`), positivity
from `MetricFlowPair.regularPartHeatKernel_pos`. -/
theorem thm1569LimitKernelSlice : Thm1569LimitKernelSliceStatement.{u} := by
  intro R hRt x₀ c₁ s₁ h₁ h1x p₁
  have hRo : R.times.OrdConnected := by rw [hRt]; exact ordConnected_Iic
  have hRl : ∀ t ∈ R.times, ∃ s ∈ R.times, s < t := by
    rw [hRt]
    exact fun t ht => ⟨t - 1, by simp only [mem_Iic] at ht ⊢; linarith, by linarith⟩
  have hO₁ : s₁ ∈ c₁.openTimes :=
    ⟨interior_subset h₁, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 h₁)⟩
  refine ⟨?_, ?_⟩
  · have hO := _root_.Bamler.MetricFlow.isOpen_openTimes_inter_Iio hRo hRl c₁ x₀.time x₀.time.2
    have hmem : ({s | s ∈ c₁.openTimes ∧ s < x₀.time} ×ˢ (univ : Set c₁.Carrier)) ∈
        𝓝 (s₁, p₁) :=
      (hO.prod isOpen_univ).mem_nhds ⟨⟨hO₁, h1x⟩, mem_univ _⟩
    have hc := ((contMDiffOn_regularPartHeatKernel hRo hRl c₁ x₀).continuousOn).continuousAt hmem
    exact hc.comp (continuous_const.prodMk continuous_id).continuousAt
  · rw [c₁.chartValue_of_mem _ hO₁.1]
    exact R.regularPartHeatKernel_pos hRo hRl (c₁.isRegularPoint (p₁, ⟨s₁, hO₁.1⟩) hO₁.2) h1x

/-- **(L-conc) over (Lc-Λ) alone** ((Lc-K) proved). -/
theorem thm1569LimitDefectMassConc_of_continuousAt
    (hΛ : Thm1569LimitDefectContinuousAtStatement.{u} E) :
    Thm1569LimitDefectMassConcStatement.{u} E :=
  thm1569LimitDefectMassConc_of_children hΛ thm1569LimitKernelSlice

end RicciFlow.Bamler.Structure
