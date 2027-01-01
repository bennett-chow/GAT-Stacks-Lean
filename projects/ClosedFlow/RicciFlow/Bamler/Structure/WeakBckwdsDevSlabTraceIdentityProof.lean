/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabPotentialIdentitiesProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabBracketLeavesProof
import RicciFlow.Bamler.Structure.Thm1569PoleNashSomeScaleProof
import RicciFlow.Bamler.Structure.RiemannianChartJacobianContinuous
import RicciFlow.Bamler.Structure.PerelmanLaplacianLocalPullProof
import RicciFlow.Bamler.Structure.Thm1569ScalarLimitPassageProof
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.SolitonDefectTrace
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.DifferentialBracket

/-! # (Gb-2): the trace identity of the slab limit potential (J693)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Thm_limit_from_almost_cone` with
`k = n - 2` in the setting of `Lem_weak_bckwds_pseudo` (l.7165–7181): the trace of the soliton
identity (15.70) (l.5585) of the limit potential, `R + Δf = n/(2τ)`, from Theorem 15.69
(`Thm_limit_from_selfsimilar`, proof second paragraph, l.5607–5614).

Proved here:

* `limitRowTraceDefect_le_tensorError`: on a limit row, if `[T - τ₁, T - τ₀]` (`τ₀ > 0`) lies in
  the kernel slab and in the band of `selfsimilarTensorError`, the space-time trace defect is at
  most `n` times the tensor error (`(tr A)² ≤ n|A|²`, `ricciHessian_shift_trace_sq_le`).
* (Gb-2a) `weakBckwdsRowTraceDefect : WeakBckwdsRowTraceDefectStatement`, from
  `WeakBckwdsRowHyps.selfsimilar` (`IsAlmostSelfsimilar.tensor_error ≤ εᵢ`), so the defect is
  at most `n εᵢ → 0` (space-time `L¹`, not per slice).
* `limitRowTracePassage_of_children`: (Gb-2b) `LimitRowTracePassageStatement` over
  (2b-F) `LimitRowTraceChartFatouStatement` (space-time Fatou: chart slice trace integrals
  vanish along times `σₖ → s`) and (2b-C) `LimitChartTraceTimeContinuityStatement` (the chart
  trace `R + Δf` at a fixed chart point is continuous in the chart time). The pointwise step
  (2b-P) (vanishing slice integral of a continuous nonnegative integrand with `K(x₀; ·) > 0`
  gives the identity on the slice) is proved inline as in (Sc-2b).
* `weakBckwdsDevSlabPotentialTrace_of_traceChildren`: (Gb-2) over (2b-F), (2b-C).
* `weakBckwdsDevSlabPotentialSelfSimilar_of_openLeaves`: (G-b) over (w3b-loc) (the only open
  leaf of the (Gb-1) route: (1a-i), (PN-a), (w3a), (n2a) are proved), (2b-F) and (2b-C).

No `hstar`, `NashRowOriginalRadius*`, `hessTensorAt` (in statements), unproved (g)-type
Statement, SC, SC-a, FX, WC1, WC2, PW-*, K′, D, D-K, K1, K1-a, `LemWeakBckwdsPseudo`,
`CurvBall` lemma, `Box216BridgeTransport`, `Thm1569PoleNashConvergenceStatement`,
`Thm1569PoleTopSingularNullStatement`, CSR`(n, Δ ≥ 2)`, `hDevWA`, spine box, `d_s|ℛ = d_g` or
time-shift invariance is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : MeasurableSpace X.M := borel _
private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : BorelSpace X.M := ⟨rfl⟩

/-! ## (Gb-2a) -/

/-- **The space-time trace defect is at most `n` times the tensor error.** On a limit row `Z`,
if `τ₀ > 0`, `[T - τ₁, T]` lies in the kernel slab and `[T - τ₁, T - τ₀]` in the band of
`selfsimilarTensorError Z.T ε 1`, then `limitRowTraceDefect Z τ₀ τ₁ ≤ n · selfsimilarTensorError`:
pointwise `(R + Δf - n/(2τ))² ≤ n|Ric + ∇²f - g/(2τ)|²` (`ricciHessian_shift_trace_sq_le`,
`f = kernelPotential` smooth on the slab). -/
theorem limitRowTraceDefect_le_tensorError {Y : ℝ} (Z : LimitRow.{u} E Y) {τ₀ τ₁ ε : ℝ}
    (hτ₀ : 0 < τ₀) (hk : Icc (Z.T - τ₁) Z.T ⊆ Z.D.carrier)
    (hband : Icc (Z.T - τ₁) (Z.T - τ₀) ⊆
      Icc (splittingStart Z.T ε 1) (splittingEnd Z.T ε 1)) :
    limitRowTraceDefect Z τ₀ τ₁ ≤
      ENNReal.ofReal (Module.finrank ℝ E : ℝ) *
        selfsimilarTensorError Z.S.base.metric Z.K Z.T ε 1 Z.p := by
  have hN : (0 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _
  have hslice : ∀ t ∈ Icc (Z.T - τ₁) (Z.T - τ₀),
      ∫⁻ x, ENNReal.ofReal ((Z.T - t) *
          (metricScalarAt (Z.S.base.metric t) x +
            laplacian (LeviCivita (Z.S.base.metric t)) (Z.S.base.metric t)
              (kernelPotential Z.S.base.metric Z.K t Z.T Z.p) x -
            (Module.finrank ℝ E : ℝ) / (2 * (Z.T - t))) ^ 2)
        ∂conjugateKernelMeasure Z.S.base.metric Z.K Z.T Z.p t ≤
      ENNReal.ofReal (Module.finrank ℝ E : ℝ) *
        ∫⁻ x, ENNReal.ofReal ((Z.T - t) * normSq0S (Z.S.base.metric t) x 2
          (metricRicciAt (Z.S.base.metric t) x + hessTensorAt (Z.S.base.metric t)
            (kernelPotential Z.S.base.metric Z.K t Z.T Z.p) x -
          (1 / (2 * (Z.T - t))) • metricTensor0S (Z.S.base.metric t) x))
          ∂conjugateKernelMeasure Z.S.base.metric Z.K Z.T Z.p t := by
    intro t ht
    have hlt : Z.T - τ₁ < Z.T := by linarith [ht.1, ht.2]
    have htT : t < Z.T := by linarith [ht.2]
    have hf := kernelPotential_contMDiff (Z.kernel _ _ hlt hk) ht.1 htT le_rfl Z.p
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x => ?_
    have hsq := ricciHessian_shift_trace_sq_le (Z.S.base.metric t) hf (1 / (2 * (Z.T - t))) x
    have hc : 1 / (2 * (Z.T - t)) * (Module.finrank ℝ E : ℝ) =
        (Module.finrank ℝ E : ℝ) / (2 * (Z.T - t)) := by ring
    rw [hc] at hsq
    rw [← ENNReal.ofReal_mul hN]
    refine ENNReal.ofReal_le_ofReal ?_
    have hτ : 0 ≤ Z.T - t := by linarith
    calc _ ≤ (Z.T - t) * ((Module.finrank ℝ E : ℝ) * normSq0S (Z.S.base.metric t) x 2
          (metricRicciAt (Z.S.base.metric t) x + hessTensorAt (Z.S.base.metric t)
            (kernelPotential Z.S.base.metric Z.K t Z.T Z.p) x -
          (1 / (2 * (Z.T - t))) • metricTensor0S (Z.S.base.metric t) x)) :=
          mul_le_mul_of_nonneg_left hsq hτ
      _ = _ := by ring
  unfold limitRowTraceDefect selfsimilarTensorError
  refine (setLIntegral_mono' measurableSet_Icc hslice).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_of_nonneg_left (lintegral_mono_set hband) zero_le

/-- **(Gb-2a) `WeakBckwdsRowTraceDefectStatement`, proved.** Once `εᵢ ≤ τ₀`, `εᵢ ≤ τ₁⁻¹` and
`[Tᵢ - τ₁, Tᵢ]` is a row time interval (`thm1569_eventually_slab`), `[Tᵢ - τ₁, Tᵢ - τ₀]` lies in
the band `[Tᵢ - εᵢ⁻¹, Tᵢ - εᵢ]` of `IsAlmostSelfsimilar.tensor_error`
(`WeakBckwdsRowHyps.selfsimilar`), so the trace defect is at most `n εᵢ → 0`
(`limitRowTraceDefect_le_tensorError`). -/
theorem weakBckwdsRowTraceDefect : WeakBckwdsRowTraceDefectStatement.{u} E := by
  intro _ n Y X D ε y U ψ h hD τ₀ τ₁ hτ₀ hτ₀₁
  have hτ₁ : 0 < τ₁ := hτ₀.trans hτ₀₁
  have htol := h.limitRow_tolerance_tendsto hD
  have hup : Tendsto (fun i => ENNReal.ofReal (Module.finrank ℝ E : ℝ) * ENNReal.ofReal (ε i))
      atTop (𝓝 0) := by
    have h0 := ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal h.tolerance_tendsto)
      (Or.inr (ENNReal.ofReal_ne_top (r := (Module.finrank ℝ E : ℝ))))
    rwa [ENNReal.ofReal_zero, mul_zero] at h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [thm1569_eventually_slab htol hτ₁,
    h.tolerance_tendsto.eventually (ge_mem_nhds hτ₀),
    h.tolerance_tendsto.eventually (ge_mem_nhds (inv_pos.2 hτ₁))] with i hk hε1 hε2
  have hεpos := h.tolerance_pos i
  have hband : Icc ((X i).time - τ₁) ((X i).time - τ₀) ⊆
      Icc (splittingStart (X i).time (ε i) 1) (splittingEnd (X i).time (ε i) 1) := by
    have h3 : τ₁ ≤ (ε i)⁻¹ := by
      rw [le_inv_comm₀ hτ₁ hεpos]
      exact hε2
    intro t ht
    simp only [splittingStart, splittingEnd, one_pow, mul_one]
    constructor <;> linarith [ht.1, ht.2]
  exact (limitRowTraceDefect_le_tensorError (h.limitRow hD i) hτ₀ hk hband).trans
    (mul_le_mul_of_nonneg_left (h.selfsimilar i).tensor_error zero_le)

/-! ## (Gb-2b) -/

section Chart

attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf

variable {I : Set ℝ}

/-- **The chart slice trace** `R + Δf` at `c(p, s)`, `f = thm1569Potential F n x₀` on the slice
(the left side of the trace identity of `LimitRowTracePassageStatement`). -/
def limitChartTraceValue (F : MetricFlow.{u} I) (n : ℕ) (x₀ : F.SpaceTime)
    (c : F.RegularChart) {s : ℝ} (hs : s ∈ c.times) (p : c.Carrier) : ℝ :=
  metricScalarAt (c.metric s) p +
    laplacian (LeviCivita (c.metric s)) (c.metric s)
      (fun q => thm1569Potential F n x₀ (c.toSpaceTime (q, ⟨s, hs⟩))) p

variable (E) in
/-- **(2b-F) Space-time chart Fatou for the trace defect.** In the setting of
`LimitRowTracePassageStatement`, if the row space-time trace defects tend to `0` on every
`[T - τ₁, T - τ₀]`, then for every regular chart `c` and relatively open chart time `s < 0`
there are relatively open chart times `σₖ < 0`, `σₖ → s`, on whose slices
`∫ (R + Δf - n/(2τ))² K(x₀; ·) dg_{σₖ} = 0`, `τ = -σₖ`.

*Source:* Theorem 15.69, proof second paragraph (l.5612–5613); Bamler II Theorem 9.31
(`Thm_smooth_convergence` (a)); `Cor_RRstar_RR` (l.5264); Theorem 9.12(f).
*Why true.* `s` has a neighbourhood `(s - δ, s + δ) ⊆ c.openTimes ∩ (-∞, 0)` (`𝓝[≤ 0] s = 𝓝 s`).
As (Sc-2a1)/(Sc-2a) (`Thm1569ScalarChartPullbackStatement`, `thm1569ScalarChartFatou_of_pullback`)
but in space-time: the glued maps of the proved `limitRowSmoothConvergenceAlong'` (window from
`Thm1569WindowSetting`) pull back the row metrics and the kernel densities in `C^∞_loc` on
`(s - δ, s + δ) × Q`, `Q ⋐ c.Carrier` (`D.density_joint`, `D.slice_metric`; potentials as in the
proved `Thm1569ChartSlicePotentialC2Statement`); with comparison functions
`Hₖ(s', q) = 1_{Uₖ} τ(trₖ - n/(2τ))² (vₖ ∘ ψₖ) Jₖ`, Fatou on the product measure and change of
variables bound `∫_{s-δ}^{s+δ} ∫ τ(tr - n/(2τ))² K dg_{s'} ds'` by `liminf` of the row defects
on `[T - (δ - s), T - (-s - δ)]`, which is `0`. The slice integrals are measurable in `s'` (joint
continuity), so they vanish for a.e. `s'`, hence along a sequence `σₖ → s` (`τ ≥ -s - δ > 0`).
*Model:* Gaussian limit: every integrand is `0`, `σₖ = s`.
*Size:* 250–400; split as (Sc-2a1): (F-i) Thm 9.31 read on the chart space-time box (maps,
weights, `C²` potential convergence, push-forward `≤ ν^k`), (F-ii) Fatou on the product and the
a.e.-to-sequence step (60–100). -/
def LimitRowTraceChartFatouStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 →
        (∀ τ₀ τ₁ : ℝ, 0 < τ₀ → τ₀ < τ₁ →
          Tendsto (fun k => limitRowTraceDefect (Z (φ k)) τ₀ τ₁) atTop (𝓝 0)) →
        ∀ (c : R.flow.RegularChart) (s : ℝ), s ∈ c.openTimes → s < 0 →
          ∃ (σ : ℕ → ℝ) (hσ : ∀ k, σ k ∈ c.openTimes), Tendsto σ atTop (𝓝 s) ∧
            (∀ k, σ k < 0) ∧ ∀ k,
              ∫⁻ p, ENNReal.ofReal
                  ((limitChartTraceValue R.flow (Module.finrank ℝ E) x₀ c (hσ k).1 p -
                      (Module.finrank ℝ E : ℝ) / (2 * -σ k)) ^ 2 *
                    thm1569ChartKernel R.flow x₀ c (hσ k).1 p)
                ∂(riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric (σ k))) = 0

/-- **(2b-C) The chart trace is continuous in the chart time.** For a metric flow pair over
`(-∞, 0]` with times `(-∞, 0]`, `x₀` at time `0`, a regular chart `c` and a chart point `p`, the
chart slice trace `R + Δf` at `c(p, s')` (`f = thm1569Potential`) tends to its value at `s` as
`s' → s` through relatively open chart times, `s < 0`.

*Source:* Bamler II Theorem 9.12(a), (f) (the regular part is a smooth Ricci flow space-time and
`K(x₀; ·)` is smooth and positive on `ℛ_{< 𝔱(x₀)}`).
*Why true.* `c.isRicciFlowOn.locallySmooth`: the chart metric is jointly smooth on compact
slabs of `c.times`, so `R(g_{s'})(p)` and the Christoffel symbols at `p` are continuous in `s'`;
`(s', q) ↦ K(x₀; c(q, s'))` is jointly smooth on `c.openTimes ∩ (-∞, 0) × c.Carrier`
(`contMDiffOn_regularPartHeatKernel`) and positive (`regularPartHeatKernel_pos`), so the spatial
`2`-jet of `f(·, s') = -log K - (n/2) log(-4πs')` at `p` is continuous in `s'`, and `Δf(p)` is a
polynomial in these jets and `g⁻¹`. *Model:* `R = 0`, `Δf = n/(-2s')`.
*Size:* 80–150 (joint-smoothness transport of `metricScalarAt` and `laplacian` in a chart). -/
def LimitChartTraceTimeContinuityStatement : Prop :=
  ∀ (R : MetricFlowPair.{u} (Iic (0 : ℝ))), R.times = Iic 0 →
    ∀ (n : ℕ) (x₀ : R.flow.SpaceTime), (x₀.time : ℝ) = 0 →
      ∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.openTimes), s < 0 →
        ∀ (p : c.Carrier) (σ : ℕ → ℝ) (hσ : ∀ k, σ k ∈ c.openTimes),
          Tendsto σ atTop (𝓝 s) →
          Tendsto (fun k => limitChartTraceValue R.flow n x₀ c (hσ k).1 p) atTop
            (𝓝 (limitChartTraceValue R.flow n x₀ c hs.1 p))

/-- **(Gb-2b) `LimitRowTracePassageStatement` over (2b-F) and (2b-C).** On each slice `σₖ` of
(2b-F) the integrand `(R + Δf - n/(2τ))² K(x₀; ·)` is continuous and nonnegative with zero
`vol_{g_{σₖ}}`-integral, and `K(x₀; ·) > 0`, so the trace identity holds at `σₖ` (2b-P, as in
(Sc-2b)); (2b-C) and `n/(2(-σₖ)) → n/(2(-s))` pass it to `s`. -/
theorem limitRowTracePassage_of_children
    (hfat : LimitRowTraceChartFatouStatement.{u} E)
    (hcont : LimitChartTraceTimeContinuityStatement.{u}) :
    LimitRowTracePassageStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ hW x₀ hx₀ hdef c s hs hs0 p
  have hI0 : R.times = Iic 0 := hZ.2.1
  have hIo : R.times.OrdConnected := by rw [hI0]; exact ordConnected_Iic
  have hIl : ∀ t ∈ R.times, ∃ s ∈ R.times, s < t := fun t ht => by
    rw [hI0] at ht ⊢
    exact ⟨t - 1, mem_Iic.2 (by linarith [mem_Iic.1 ht]), by linarith⟩
  obtain ⟨σ, hσ, hσs, hσ0, hσint⟩ := hfat Y Z hlim φ R C hZ hW x₀ hx₀ hdef c s hs hs0
  have hpt : ∀ k, limitChartTraceValue R.flow (Module.finrank ℝ E) x₀ c (hσ k).1 p =
      (Module.finrank ℝ E : ℝ) / (2 * -σ k) := by
    intro k
    have hsx : σ k < x₀.time := by rw [hx₀]; exact hσ0 k
    have hK := thm1569ChartKernel_contMDiff hIo hIl x₀ c (hσ k) hsx
    have hpos := thm1569ChartKernel_pos R hIo hIl x₀ c (hσ k) hsx
    have hf := thm1569ChartPotential_contMDiff (n := Module.finrank ℝ E) (hσ k).1 hK hpos
    have hV : Continuous (limitChartTraceValue R.flow (Module.finrank ℝ E) x₀ c (hσ k).1) :=
      ((metricScalar_smooth (c.metric (σ k))).add
        (contMDiff_laplacian_leviCivita (c.metric (σ k)) hf)).continuous
    have := RicciFlow.Analysis.Heat.SmoothKernel.borelSpace_borelOf c.Carrier
    have := riemannianVolumeMeasure_isOpenPosMeasure (I := 𝓡 c.dim) (M := c.Carrier)
      (c.metric (σ k))
    have hzero := eq_zero_of_continuous_of_lintegral_ofReal_eq_zero
      (((hV.sub continuous_const).pow 2).mul hK.continuous)
      (fun q => mul_nonneg (sq_nonneg _) (hpos q).le) (hσint k) p
    exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1
      ((mul_eq_zero.1 hzero).resolve_right (hpos p).ne'))
  have h1 := hcont R hI0 (Module.finrank ℝ E) x₀ hx₀ c s hs hs0 p σ hσ hσs
  have h2 : Tendsto (fun k => (Module.finrank ℝ E : ℝ) / (2 * -σ k)) atTop
      (𝓝 ((Module.finrank ℝ E : ℝ) / (2 * -s))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.mul hσs.neg)
      (mul_pos two_pos (neg_pos.2 hs0)).ne'
  exact tendsto_nhds_unique (Tendsto.congr hpt h1) h2

end Chart

/-- **(Gb-2) `WeakBckwdsDevSlabPotentialTraceStatement` over (2b-F) and (2b-C)**: (Gb-2a) is
proved (`weakBckwdsRowTraceDefect`). -/
theorem weakBckwdsDevSlabPotentialTrace_of_traceChildren
    (hfat : LimitRowTraceChartFatouStatement.{u} E)
    (hcont : LimitChartTraceTimeContinuityStatement.{u}) :
    WeakBckwdsDevSlabPotentialTraceStatement.{u} E :=
  weakBckwdsDevSlabPotentialTrace_of_children weakBckwdsRowTraceDefect
    (limitRowTracePassage_of_children hfat hcont)

/-- **(G-b) `WeakBckwdsDevSlabPotentialSelfSimilarStatement` over its open leaves**: (w3b-loc)
`RiemannianChartJacobianImageLocalStatement` (the one open leaf of the (Gb-1) route; (1a-i),
(PN-a) `thm1569PoleNashSomeScale`, (w3a) `riemannianChartJacobianContinuousOn` and (n2a)
`laplacianLocalPullAt` are proved), (2b-F) and (2b-C). -/
theorem weakBckwdsDevSlabPotentialSelfSimilar_of_openLeaves
    (hw3b : RiemannianChartJacobianImageLocalStatement.{uE, u, u} E)
    (hfat : LimitRowTraceChartFatouStatement.{u} E)
    (hcont : LimitChartTraceTimeContinuityStatement.{u}) :
    WeakBckwdsDevSlabPotentialSelfSimilarStatement.{u} E :=
  weakBckwdsDevSlabPotentialSelfSimilar_of_bracket_trace
    (weakBckwdsDevSlabPotentialBracket_of_nonCircularLeaves (thm1569PoleNashSomeScale E)
      (riemannianChartJacobianContinuousOn E) hw3b laplacianLocalPullAt laplacianLocalPullAt)
    (weakBckwdsDevSlabPotentialTrace_of_traceChildren hfat hcont)

end RicciFlow.Bamler.Structure
