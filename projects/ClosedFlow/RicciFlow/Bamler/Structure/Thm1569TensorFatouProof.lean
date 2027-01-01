/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowTraceChartFatouProof
import RicciFlow.Bamler.Structure.Thm1569FourNoDevWA
import DifferentialGeometry.Geometry.Metric.RicciSoliton.TensorForm
import DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.Metric
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricContinuity

/-! # Theorem 15.69, (T-2): passage of the tensor identity to the limit, split (J711)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69
(`Thm_limit_from_selfsimilar`, l.5581), (`eq_soliton_eq_limit_1`, l.5585), proof second
paragraph, "Passing these properties to the limit" (l.5612–5613), with Bamler II
(arXiv:2008.09298v2) Theorem 9.31 (`Thm_smooth_convergence` (a)) and Theorem 9.12(f)
(`dν_{x₀;s} = K(x₀; ·) dg_s` on `ℛ_s`).

`Thm1569TensorLimitPassageStatement` (`Thm1569TensorSplit.lean:231`, frozen) is closed here
(`thm1569TensorLimitPassage_of_box`), the tensor analogue of J700's (2b-F), over

* (T-2-box) `Thm1569TensorChartBoxStatement`: Theorem 9.31 read on a space-time chart box
  `(a, b) × c.Carrier`, `[a, b] ⊆ c.openTimes`, `b < 0`: a pull-back comparison family `Hₖ` for
  the chart integrand `2τ |Ric + ∇²f - g/(2τ)|² K(x₀; ·)` (`thm1569ChartTensorIntegrand`) whose
  box integrals are bounded by the row band defects `thm1569RowTensorDefect` on `[-b, -a]`;
* (T-2-C) `Thm1569ChartFrameDefectTimeContinuityStatement`: at a fixed chart point the frame
  defect of `Ric + ∇²f - g/(2τ)` is continuous in the chart time (as (2b-C) for the trace).

Proved here:

* (T-2-id) `thm1569FrameDefect_eq_ofReal_frameNormSq` and `thm1569FrameNormSq_continuous`
  (model-general, `M : Type*`): the frame supremum `thm1569FrameDefect` is the tensor norm
  `normSq0S` of `Ric + ∇²f - c g`, which is continuous in the point.
* (T-2-P) the pointwise step: a vanishing slice integral of `2τ · defect · K(x₀; ·)` with
  `K(x₀; ·) > 0` makes the frame defect vanish on the slice (continuity from (T-2-id)).
* (T-2-fat) the generic space-time Fatou `exists_seq_slice_lintegral_eq_zero_of_spaceTimeFatou`
  (J700, `LimitRowTraceChartFatouProof.lean:108`) gives good times `σₖ → s`.
* `thm1569_four_coneALE_noCSR_tensorBox`: Theorem 15.69 at `Δ = 4` in every dimension over (T-1a),
  (T-2-box), (T-2-C), `hK`, `hP` and (ER-fwd).

`hessianSec` appears only inside the (T-2-id) proofs and the auxiliary `thm1569FrameNormSq`; no
statement Prop mentions `hessTensorAt` or `hessianSec`.

No `hstar`, `NashRowOriginalRadius*`, unproved (g)-type Statement, SC, SC-a, FX, WC1, WC2, PW-*,
K′, D, D-K, K1, K1-a, `LemWeakBckwdsPseudo`, `CurvBall` lemma, `Box216BridgeTransport`,
`Thm1569TensorStatement` (directly), `pointedNashBasicProperties_on_interval`,
`Thm1569PoleNashConvergenceStatement`, `Thm1569PoleTopSingularNullStatement`, CSR, `hDevWA`,
spine box, `d_s|ℛ = d_g` or time-shift invariance is used by the (T-2) closer.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## (T-2-id): the frame supremum is the (continuous) tensor norm -/

section Frame

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The tensor norm `|Ric + ∇²f - c g|²_g` at `p` (`∇²f = hessianSec` of the Levi-Civita
covariant derivative). Auxiliary: statements use `thm1569FrameDefect`. -/
def thm1569FrameNormSq (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (c : ℝ) (p : M) : ℝ :=
  normSq0S g p 2 (metricRicciAt g p + hessianSec (metricCov g) (metricCov_smooth g) f hf p -
    c • metricTensor0S g p)

theorem thm1569FrameNormSq_nonneg (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (c : ℝ) (p : M) : 0 ≤ thm1569FrameNormSq g hf c p :=
  normSq0S_nonneg g p 2 _

/-- The tensor norm of `Ric + ∇²f - c g` is continuous. -/
theorem thm1569FrameNormSq_continuous (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (c : ℝ) :
    Continuous (thm1569FrameNormSq g hf c) := by
  have h := normSq0S_cont g
    (metricRicci g + hessianSec (metricCov g) (metricCov_smooth g) f hf - c • metricTensorField g)
  unfold thm1569FrameNormSq
  convert h using 3 with x
  ext v
  simp [metricTensorField_apply, metricTensor0S_apply]

variable [I.Boundaryless] in
/-- In a `g`-orthonormal frame the sum of squared entries of `Ric + ∇²f - c g` is its tensor
norm. -/
theorem thm1569FrameSum_eq_frameNormSq (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (c : ℝ) {p : M}
    (e : Fin (Module.finrank ℝ E') → TangentSpace I p)
    (he : ∀ j k, g.inner p (e j) (e k) = if j = k then 1 else 0) :
    ∑ j, ∑ k, (metricRicciAt g p (vec2 (e j) (e k)) + hessFun g f p (e j) (e k) -
        c * g.inner p (e j) (e k)) ^ 2 = thm1569FrameNormSq g hf c p := by
  have hON : ∀ j k, g.inner p (thm1569OrthonormalFrameBasis g e he j)
      (thm1569OrthonormalFrameBasis g e he k) = if j = k then 1 else 0 := by
    intro j k
    rw [thm1569OrthonormalFrameBasis_apply, thm1569OrthonormalFrameBasis_apply, he]
  unfold thm1569FrameNormSq
  rw [normSq0S_two_eq_sum_sq_of_orthonormal g (thm1569OrthonormalFrameBasis g e he) hON]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  have hv : (fun i : Fin 2 => if i = 0 then thm1569OrthonormalFrameBasis g e he j
      else thm1569OrthonormalFrameBasis g e he k) = vec2 (e j) (e k) := by
    funext i
    simp only [thm1569OrthonormalFrameBasis_apply, vec2]
  rw [hv]
  congr 1
  simp only [Tensor0SSpace.sub_apply, Tensor0SSpace.add_apply, Tensor0SSpace.smul_apply,
    hessianSec_metricCov_eq_hessFun, metricTensor0S_apply, smul_eq_mul]
  rfl

variable [I.Boundaryless] in
/-- **(T-2-id)** The frame supremum `thm1569FrameDefect` of a smooth potential is the tensor norm
of `Ric + ∇²f - c g`. -/
theorem thm1569FrameDefect_eq_ofReal_frameNormSq [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (c : ℝ)
    (p : M) : thm1569FrameDefect g f c p = ENNReal.ofReal (thm1569FrameNormSq g hf c p) := by
  obtain ⟨e₀, he₀⟩ := thm1569_exists_orthonormalFrame g p
  unfold thm1569FrameDefect
  apply le_antisymm
  · exact iSup₂_le fun e he => le_of_eq (by rw [thm1569FrameSum_eq_frameNormSq g hf c e he])
  · exact le_iSup₂_of_le e₀ he₀ (le_of_eq (by rw [thm1569FrameSum_eq_frameNormSq g hf c e₀ he₀]))

end Frame

/-! ## Chart objects and the children -/

section Chart

attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf

variable {I : Set ℝ}

open scoped Classical in
/-- **The chart tensor integrand** `2τ |Ric + ∇²f - g/(2τ)|² K(x₀; ·)` at `c(p, t)`,
`τ = 𝔱(x₀) - t`, `f = thm1569Potential F n x₀` on the slice, the squared norm being the frame
defect `thm1569FrameDefect` (`0` at times outside the chart). -/
def thm1569ChartTensorIntegrand (F : MetricFlow.{u} I) (n : ℕ) (x₀ : F.SpaceTime)
    (c : F.RegularChart) (t : ℝ) (p : c.Carrier) : ℝ≥0∞ :=
  if ht : t ∈ c.times then
    ENNReal.ofReal (2 * ((x₀.time : ℝ) - t)) *
      thm1569FrameDefect (c.metric t)
        (fun q => thm1569Potential F n x₀ (c.toSpaceTime (q, ⟨t, ht⟩)))
        (1 / (2 * ((x₀.time : ℝ) - t))) p *
      ENNReal.ofReal (thm1569ChartKernel F x₀ c ht p)
  else 0

/-- **(T-2-C) The chart frame defect is continuous in the chart time.** For a metric flow pair
over `(-∞, 0]` with times `(-∞, 0]`, `x₀` at time `0`, a regular chart `c` and a chart point
`p`, the frame defect `|Ric + ∇²f - g/(2τ)|²` at `c(p, s')` (`f = thm1569Potential`,
`τ = 𝔱(x₀) - s'`) tends to its value at `s` as `s' → s` through relatively open chart times,
`s < 0`.

*Source:* Bamler II Theorem 9.12(a), (f) (the regular part is a smooth Ricci flow space-time and
`K(x₀; ·)` is smooth and positive on `ℛ_{< 𝔱(x₀)}`).
*Why true.* As (2b-C) `LimitChartTraceTimeContinuityStatement`: the chart metric is jointly smooth
in `(s', q)` on compact slabs of `c.times` (`c.isRicciFlowOn`), so `Ric(g_{s'})(p)`, `g_{s'}(p)`
and the Christoffel symbols at `p` are continuous in `s'`; `(s', q) ↦ K(x₀; c(q, s'))` is jointly
smooth and positive (`contMDiffOn_regularPartHeatKernel`, `regularPartHeatKernel_pos`), so the
spatial `2`-jet of `f(·, s')` at `p` is continuous in `s'`. The frame defect is
`ofReal |A|²_g` (`thm1569FrameDefect_eq_ofReal_frameNormSq`) with `A = Ric + ∇²f - g/(2τ)`, and
in coordinates `|A|²_g = g^{ia} g^{jb} A_{ij} A_{ab}` is a polynomial in these jets and `g⁻¹`.
*Model:* Gaussian limit: the defect is `0` at every time. *Size:* 100–160 (shares the jet
transport of (2b-C)). -/
def Thm1569ChartFrameDefectTimeContinuityStatement : Prop :=
  ∀ (R : MetricFlowPair.{u} (Iic (0 : ℝ))), R.times = Iic 0 →
    ∀ (n : ℕ) (x₀ : R.flow.SpaceTime), (x₀.time : ℝ) = 0 →
      ∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.openTimes), s < 0 →
        ∀ (p : c.Carrier) (σ : ℕ → ℝ) (hσ : ∀ k, σ k ∈ c.openTimes),
          Tendsto σ atTop (𝓝 s) →
          Tendsto (fun k => thm1569FrameDefect (c.metric (σ k))
              (fun q => thm1569Potential R.flow n x₀ (c.toSpaceTime (q, ⟨σ k, (hσ k).1⟩)))
              (1 / (2 * ((x₀.time : ℝ) - σ k))) p) atTop
            (𝓝 (thm1569FrameDefect (c.metric s)
              (fun q => thm1569Potential R.flow n x₀ (c.toSpaceTime (q, ⟨s, hs.1⟩)))
              (1 / (2 * ((x₀.time : ℝ) - s))) p))

/-- **(T-2-P) The pointwise step.** At a relatively open chart time `s < 𝔱(x₀)` of a metric flow
pair (times order-connected, no least time), if `∫ 2τ |Ric + ∇²f - g/(2τ)|² K(x₀; ·) dg_s = 0`
then the frame defect vanishes everywhere on the slice: the integrand is
`ofReal (2τ |A|² K)` with `|A|²` continuous (T-2-id) and `K(x₀; ·) > 0` continuous. -/
theorem thm1569ChartFrameDefect_eq_zero_of_lintegral {I₀ : Set ℝ} (P : MetricFlowPair.{u} I₀)
    (hI : P.times.OrdConnected) (hIl : ∀ t ∈ P.times, ∃ s ∈ P.times, s < t) (n : ℕ)
    (x₀ : P.flow.SpaceTime) (c : P.flow.RegularChart) {s : ℝ} (hs : s ∈ c.openTimes)
    (hsx : s < x₀.time)
    (h0 : ∫⁻ p, thm1569ChartTensorIntegrand P.flow n x₀ c s p
      ∂(riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric s)) = 0) (p : c.Carrier) :
    thm1569FrameDefect (c.metric s)
      (fun q => thm1569Potential P.flow n x₀ (c.toSpaceTime (q, ⟨s, hs.1⟩)))
      (1 / (2 * ((x₀.time : ℝ) - s))) p = 0 := by
  have hτ : 0 < 2 * ((x₀.time : ℝ) - s) := by linarith
  have hK := thm1569ChartKernel_contMDiff hI hIl x₀ c hs hsx
  have hpos := thm1569ChartKernel_pos P hI hIl x₀ c hs hsx
  have hf := thm1569ChartPotential_contMDiff (n := n) hs.1 hK hpos
  have hcong : ∀ q, thm1569ChartTensorIntegrand P.flow n x₀ c s q =
      ENNReal.ofReal (2 * ((x₀.time : ℝ) - s) *
        thm1569FrameNormSq (c.metric s) hf (1 / (2 * ((x₀.time : ℝ) - s))) q *
        thm1569ChartKernel P.flow x₀ c hs.1 q) := by
    intro q
    simp only [thm1569ChartTensorIntegrand, dite_eq_left hs.1]
    rw [thm1569FrameDefect_eq_ofReal_frameNormSq (c.metric s) hf, ← ENNReal.ofReal_mul hτ.le,
      ← ENNReal.ofReal_mul (mul_nonneg hτ.le (thm1569FrameNormSq_nonneg _ _ _ _))]
  rw [lintegral_congr hcong] at h0
  have := RicciFlow.Analysis.Heat.SmoothKernel.borelSpace_borelOf c.Carrier
  have := riemannianVolumeMeasure_isOpenPosMeasure (I := 𝓡 c.dim) (M := c.Carrier)
    (c.metric s)
  have hzero := eq_zero_of_continuous_of_lintegral_ofReal_eq_zero
    ((continuous_const.mul (thm1569FrameNormSq_continuous (c.metric s) hf _)).mul
      hK.continuous)
    (fun q => mul_nonneg (mul_nonneg hτ.le (thm1569FrameNormSq_nonneg _ _ _ _)) (hpos q).le)
    h0 p
  rw [thm1569FrameDefect_eq_ofReal_frameNormSq (c.metric s) hf,
    ((mul_eq_zero.1 ((mul_eq_zero.1 hzero).resolve_right (hpos p).ne')).resolve_left hτ.ne'),
    ENNReal.ofReal_zero]

end Chart

section Box

attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **(T-2-box) Theorem 9.31 read on a space-time chart box: the pull-back comparison family for
the tensor defect.** In the setting of `Thm1569TensorLimitPassageStatement`, for a regular chart
`c` and a box `[a, b] ⊆ c.openTimes`, `a < b < 0`, there are `Hₖ : ℝ → c.Carrier → [0, ∞]` with
`Hₖ t` `vol_{g_t}`-a.e.-measurable, `2τ |Ric + ∇²f - g/(2τ)|² K(x₀; ·) ≤ liminf Hₖ t`
`vol_{g_t}`-a.e. at every `t ∈ (a, b)` (`thm1569ChartTensorIntegrand`, `τ = -t`), the slice
integrals `t ↦ ∫ Hₖ t dg_t` a.e.-measurable on `(a, b)`, and eventually
`∫_a^b ∫ Hₖ t dg_t dt ≤ thm1569RowTensorDefect (Z (φ k)) (-b) (-a)` (row times `[T + a, T + b]`).

*Source:* Bamler II (arXiv:2008.09298v2) Theorem 9.31 (`Thm_smooth_convergence`, (a)), via the
proved `limitRowSmoothConvergenceAlong'` along `φ` on a window `(a', 0) ∋ [a, b]`
(`Thm1569WindowSetting`); `Cor_RRstar_RR` (l.5264, `ℛ ⊆ ℛ*` via CSR(n,1)); Theorem 9.12(f).
*Why true.* Exactly as (2b-F-box) `LimitRowTraceChartBoxStatement`
(`LimitRowTraceChartFatouProof.lean:203`) with the trace integrand `τ (R + Δf - n/(2τ))²` replaced
by `2τ |Ric + ∇²f - g/(2τ)|²`: take the time-preserving maps `ψₖ` of Thm 9.31 on the exhaustion
`Uₖ` of `ℛ` and `Hₖ(t, p) = 1_{Uₖ} ofReal(2τ) Dₖ (vₖ ∘ ψₖ) Jₖ` at `c(p, t)`, `Dₖ` the row frame
defect `thm1569FrameDefect` of `Ric + ∇²fₖ - g/(2τ)` at `ψₖ(c(p, t))`, `vₖ` the row kernel
density, `Jₖ = dvol(ψₖ^* gₖ)/dvol(g_t)`. `ψₖ^* gₖ → g`, `vₖ ∘ ψₖ → K(x₀; ·) > 0` in `C^∞_loc`
give `C²` convergence of the pulled-back potentials, and the frame defect is a continuous function
of the metric and the `2`-jet of the potential (`thm1569FrameDefect_eq_ofReal_frameNormSq`,
naturality of `Ric`, `∇²` and `|·|_g` under isometries `ψₖ : (U, ψₖ^* gₖ) → (ψₖ U, gₖ)`), so
`Hₖ → thm1569ChartTensorIntegrand` pointwise. Injectivity of `ψₖ`, the area formula
(`riemannianChartJacobianImageLocal`) and `t ↦ Tₖ + t` give `∫_a^b ∫ Hₖ ≤ ∫_{-b}^{-a} ∫ 2τ Dₖ
dν^k_{T-τ} dτ`. `t ↦ ∫ Hₖ t dg_t` is lower semicontinuous (jointly continuous integrand on the
open set `ψₖ(Uₖ)`). *Model:* Gaussian limit: every integrand vanishes, `Hₖ = 0`.
*Size:* 200–300; shares (box-i) maps/weights/`C²` potentials and (box-ii) time measurability and
translation with (2b-F-box); only the integrand's `C²`-continuity differs. -/
def Thm1569TensorChartBoxStatement : Prop :=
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
                thm1569ChartTensorIntegrand R.flow (Module.finrank ℝ E) x₀ c t p ≤
                  liminf (fun k => H k t p) atTop) ∧
            (∀ k, AEMeasurable
              (fun t => ∫⁻ p, H k t p
                ∂(riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric t)))
              (volume.restrict (Ioo a b))) ∧
            ∀ᶠ k in atTop,
              ∫⁻ t in Ioo a b, ∫⁻ p, H k t p
                  ∂(riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric t)) ≤
                thm1569RowTensorDefect (Z (φ k)) (-b) (-a)

/-- **(T-2) `Thm1569TensorLimitPassageStatement` over (T-2-box) and (T-2-C).** Choose a box
`[a, b] ⊆ c.openTimes`, `a < s < b < 0` (`exists_Icc_subset_openTimes_of_neg`); (T-2-box) and the
generic space-time Fatou `exists_seq_slice_lintegral_eq_zero_of_spaceTimeFatou` with the row band
defects on `[-b, -a]` (`→ 0` by hypothesis) give `σₖ ∈ (a, b)`, `σₖ → s`, with vanishing slice
integrals of `2τ |Ric + ∇²f - g/(2τ)|² K(x₀; ·)`; (T-2-P) makes the frame defect vanish at
`(p, σₖ)`, and (T-2-C) passes this to `(p, s)`. -/
theorem thm1569TensorLimitPassage_of_box (hbox : Thm1569TensorChartBoxStatement.{u} E)
    (hcont : Thm1569ChartFrameDefectTimeContinuityStatement.{u}) :
    Thm1569TensorLimitPassageStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ hW x₀ hx₀ hdef c s hs hsx p
  have hI0 : R.times = Iic 0 := hZ.2.1
  have hIo : R.times.OrdConnected := by rw [hI0]; exact ordConnected_Iic
  have hIl : ∀ t ∈ R.times, ∃ s ∈ R.times, s < t := fun t ht => by
    rw [hI0] at ht ⊢
    exact ⟨t - 1, mem_Iic.2 (by linarith [mem_Iic.1 ht]), by linarith⟩
  have hs0 : s < 0 := by rw [← hx₀]; exact hsx
  obtain ⟨a, b, has, hsb, hb0, habo⟩ := exists_Icc_subset_openTimes_of_neg hI0 c hs hs0
  obtain ⟨H, hHm, hHle, hGm, hHint⟩ :=
    hbox Y Z hlim φ R C hZ hW x₀ hx₀ c a b (has.trans hsb) hb0 habo
  have hd := hdef (-b) (-a) (by linarith) (by linarith)
  obtain ⟨σ, hσ, hσs⟩ := exists_seq_slice_lintegral_eq_zero_of_spaceTimeFatou
    (μ := fun t => riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric t))
    (f := thm1569ChartTensorIntegrand R.flow (Module.finrank ℝ E) x₀ c) (H := H)
    ⟨has, hsb⟩ hHm hHle hGm hd hHint
  have hσo : ∀ k, σ k ∈ c.openTimes := fun k => habo (Ioo_subset_Icc_self (hσ k).1)
  have hpt : ∀ k, thm1569FrameDefect (c.metric (σ k))
      (fun q => thm1569Potential R.flow (Module.finrank ℝ E) x₀
        (c.toSpaceTime (q, ⟨σ k, (hσo k).1⟩)))
      (1 / (2 * ((x₀.time : ℝ) - σ k))) p = 0 := by
    intro k
    have hsxk : σ k < x₀.time := by rw [hx₀]; exact (hσ k).1.2.trans hb0
    exact thm1569ChartFrameDefect_eq_zero_of_lintegral R hIo hIl (Module.finrank ℝ E) x₀ c
      (hσo k) hsxk (hσ k).2 p
  have h1 := hcont R hI0 (Module.finrank ℝ E) x₀ hx₀ c s hs hs0 p σ hσo hσs
  exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun k => (hpt k).symm)

end Box

/-- **Theorem 15.69 at `Δ = 4` in every dimension over (T-1a), (T-2-box), (T-2-C), `hK`, `hP`,
(ER-fwd)**: J697's `thm1569_four_coneALE_noCSR_children` with (T-2) closed by
`thm1569TensorLimitPassage_of_box`. -/
theorem thm1569_four_coneALE_noCSR_tensorBox
    (hband : ∀ (n : ℕ) [NeZero n],
      Thm1569RowTensorBandStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hbox : ∀ (n : ℕ) [NeZero n],
      Thm1569TensorChartBoxStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hcont : Thm1569ChartFrameDefectTimeContinuityStatement.{0})
    (hK : ∀ (n : ℕ) [NeZero n], Thm1569KernelStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hP : ∀ (n : ℕ) [NeZero n], Thm1569StructureStatement.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hF : ∀ (n : ℕ) [NeZero n],
      Thm1569SlabRadiusForwardExistenceStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4) :
    ∀ (n : ℕ) [NeZero n], Thm1569Statement.{0, 0} (EuclideanSpace ℝ (Fin n)) n 4 :=
  thm1569_four_coneALE_noCSR_children hband
    (fun n _ => thm1569TensorLimitPassage_of_box (hbox n) hcont) hK hP hF

end RicciFlow.Bamler.Structure
