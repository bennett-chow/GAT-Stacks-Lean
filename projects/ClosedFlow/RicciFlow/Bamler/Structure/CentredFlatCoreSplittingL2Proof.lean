/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredFlatCoreSplittingL2
import RicciFlow.Bamler.Structure.CentredFlatCoreChartImageL2Proof
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingHessianSmall
import RicciFlow.Bamler.Structure.StrongSplittingGramLp
import RicciFlow.Bamler.Structure.StrongSplittingMonotonicity
import RicciFlow.Bamler.Structure.LemWeakBckwdsPseudoRows
import RicciFlow.Geometry.Operator.Gradient.InnerFamilyContinuity
import RicciFlow.Analysis.Manifold.ChartKernelTransfer

/-! # The centred splitting chart `L²` decay over two chart children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`
(TeX lines 7095–7135), with `Prop_properties_splitting_map` and the definition of strong
splitting maps.

`centredSplittingChartL2Decay_of_children` proves `CentredSplittingChartL2DecayStatement`
(`CentredFlatCoreSplittingL2.lean`) over two children:

* `CentredChartKernelFloorStatement` (heat kernel lower bound): the conjugate kernel based at
  `(pᵢ, zᵢ)` is eventually bounded below by `c(η, R) > 0` on `χᵢ(B̄(0, R))` at the times
  `zᵢ + σ`, `σ ∈ [-1/8, -η]`;
* `CentredChartJetComparisonStatement` (local chart geometry, no PDE): under flat window
  convergence, the Euclidean chart Hessian and chart Gram entries of any smooth function are
  eventually controlled pointwise by the Riemannian ones, up to errors `εᵢ |∇v|²`, `εᵢ → 0`.

## Proved glue

* Strong splitting at `2δᵢ` (`IsStrongSplittingMap.mono`) and the same kernel restricted over a
  regular collar (`IsEvolvingHeatKernel.restrict_of_collar`) give, with a fixed tolerance
  `ε₀ = min η (1/16)`: the conjugate space-time Hessian energy over `[zᵢ - 1/8, zᵢ - ε₀]` is
  `≤ 4 δᵢ / ε₀` (`hessian_energy_le_on_epsilon_band`), and at every time of that window the
  conjugate `L²` norm of every Gram error is `≤ √(18 δᵢ / ε₀) 3^{1/ε₀}`
  (`gram_rpow_integral_le_on_epsilon_band`, `p = 2`).
* Chart transfer: the area inequality with ellipticity `1/2` from the flat window and the kernel
  floor give `∫_{B(0,R)} f(χᵢ x) dx ≤ C ∫ f dν_{zᵢ + σ}`; Tonelli's inequality and a time
  translation reduce the two space-time chart integrals to these conjugate bounds.

No `hCharts`, Prop 17.3, Cor 17.2, Nash-transfer, all-`Δ`, all-`φ` or kernel-continuity input
enters the children or the glue; the `WorkingAssumptionStatement` binder of the parent is unused.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Metric Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.ChartKernelTransfer RicciFlow.Analysis.Heat.ParabolicInterior
open scoped Manifold ContDiff ENNReal NNReal Topology

local notation "E4" => EuclideanSpace ℝ (Fin 4)

universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## The two children -/

variable (E) in
/-- **Child: the conjugate kernel floor on the chart images of the past window.** Rows as in
`CentredSplittingChartL2DecayStatement` (pole times `Tᵢ = zᵢ`): for every `η > 0` and `R`,
there is `c > 0` such that eventually `K(pᵢ, Tᵢ; χᵢ x, Tᵢ + σ) ≥ c` for all `σ ∈ [-1/8, -η]`
and `x ∈ B̄(0, R)`.

*Why true.* (Bamler III, proof of `Lem_improve_rrm_10`, TeX lines 7104–7121, with
`HKCenterConstantRmBound` and Bamler II, Theorem 9.21.) The entropy bound `N ≥ -A` and
`r_Rm(pᵢ, Tᵢ) ≥ 1` place the `H_n`-centres of `(pᵢ, Tᵢ)` at times `Tᵢ - θ` within `C √θ` of `pᵢ`
in an unscathed region of bounded curvature. Under the flat window convergence the chart
images `χᵢ(B̄(0, R))` are almost Euclidean balls about `χᵢ 0 = pᵢ` at all times of
`[Tᵢ - 1/8, Tᵢ + 1/8]`, so the Gaussian lower bound of the conjugate heat kernel about an
`H_n`-centre (equivalently, Perelman's Harnack inequality along the static worldlines of the
almost flat region) gives `K ≥ c(A, η, R) > 0` there for `|σ| ≥ η`.

*Strictly smaller.* A pointwise kernel bound only; no splitting map, no derivative. -/
def CentredChartKernelFloorStatement : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (T : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (δ : ℕ → ℝ),
  (∀ i, 0 < δ i) → Tendsto δ atTop (𝓝 0) → (∀ i, δ i ≤ 1 / 100) →
  (∀ i, Icc (splittingStart (T i) (δ i) 1) (T i + 100) ⊆ (X i).domain.regular) →
  (∀ i, (X i).kernelStart ≤ splittingStart (T i) (δ i) 1) →
  (∀ i, T i + 100 ≤ (X i).time) →
  (∀ i, -A ≤ pointedNashEntropy (X i).data.S.base.metric (X i).kernel
    (splittingStart (T i) (δ i) 1) (T i) (p i)) →
  (∀ i, ENNReal.ofReal 1 ≤ curvatureRadius (X i).data.S (p i) (T i)) →
  ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (U : ℕ → Set E4) (χ : ∀ i, E4 → (X (φ i)).data.M),
  CentredChartsRegular (fun i => X (φ i)) (fun i => p (φ i)) U χ →
  FlatWindowConverges (fun i => X (φ i)) (fun i => T (φ i)) χ (-1 / 8) (1 / 8) →
    ∀ (η R : ℝ), 0 < η → ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, ∀ σ ∈ Icc (-1 / 8 : ℝ) (-η),
      ∀ x ∈ closedBall (0 : E4) R,
        c ≤ (X (φ i)).kernel (p (φ i)) (T (φ i)) (χ i x) (T (φ i) + σ)

variable (E) in
/-- **Child: chart jets against Riemannian jets** (local differential geometry). Under flat
window convergence of the pulled-back metrics on `[-1/8, 1/8]`, for every `R` there are `C ≥ 0`
and `εᵢ → 0`, `εᵢ ≥ 0`, such that eventually, at every `σ ∈ [-1/8, 1/8]`, `x ∈ B(0, R)` and
for all smooth `v, w` on the row manifold (with `g = g(Sᵢ + σ)`, `y = χᵢ x`):

* `‖D²(v ∘ χᵢ)(x)‖² ≤ C |∇²v|²_g(y) + εᵢ |∇v|²_g(y)`;
* `|⟪∇(v ∘ χᵢ), ∇(w ∘ χᵢ)⟫(x) - g(∇v, ∇w)(y)| ≤ εᵢ (|∇v|²_g(y) + |∇w|²_g(y))`.

*Why true.* Let `G = χᵢ^* g` with Christoffel symbols `Γ`. In the chart,
`D²(v ∘ χᵢ)_{ab} = ∇²v(∂_a χᵢ, ∂_b χᵢ) + Γ^c_{ab} ∂_c(v ∘ χᵢ)` (the chart Hessian formula of
`LimitFromStrongSplittingChartFormula`). The `C¹` convergence `G → δ` on
`[-1/8, 1/8] × B̄(0, R)` gives `G ≤ 2`, `G⁻¹ ≤ 2` and `sup |Γ| → 0`; hence
`|∂(v ∘ χᵢ)|² ≤ 2 |∇v|²_g`, the first term is `≤ 2 |∇²v|_g`, and
`‖D²‖² ≤ 8 |∇²v|² + 4 sup|Γ|² |∇v|²`. The chart Gram entry is `∂v · ∂w` and the Riemannian
one `G^{ab} ∂_a v ∂_b w`, which differ by at most `‖G⁻¹ - I‖ · 2 |∇v|_g |∇w|_g`.

*Strictly smaller.* Pointwise, fixed time, no PDE, no kernel and no splitting map. -/
def CentredChartJetComparisonStatement : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (S : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (U : ℕ → Set E4) (χ : ∀ i, E4 → (X i).data.M),
  CentredChartsRegular X p U χ → FlatWindowConverges X S χ (-1 / 8) (1 / 8) →
  ∀ R : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∃ ε : ℕ → ℝ, (∀ i, 0 ≤ ε i) ∧ Tendsto ε atTop (𝓝 0) ∧
    ∀ᶠ i in atTop, ∀ σ ∈ Icc (-1 / 8 : ℝ) (1 / 8), ∀ x ∈ ball (0 : E4) R,
      ∀ v w : (X i).data.M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ v →
        ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ w →
      ‖iteratedFDeriv ℝ 2 (fun x => v (χ i x)) x‖ ^ 2 ≤
          C * normSq0S ((X i).data.S.base.metric (S i + σ)) (χ i x) 2
            (hessTensorAt ((X i).data.S.base.metric (S i + σ)) v (χ i x)) +
        ε i * ((X i).data.S.base.metric (S i + σ)).inner (χ i x)
          (gradientFun ((X i).data.S.base.metric (S i + σ)) v (χ i x))
          (gradientFun ((X i).data.S.base.metric (S i + σ)) v (χ i x)) ∧
      |inner ℝ (gradient (fun x => v (χ i x)) x) (gradient (fun x => w (χ i x)) x) -
          ((X i).data.S.base.metric (S i + σ)).inner (χ i x)
            (gradientFun ((X i).data.S.base.metric (S i + σ)) v (χ i x))
            (gradientFun ((X i).data.S.base.metric (S i + σ)) w (χ i x))| ≤
        ε i * (((X i).data.S.base.metric (S i + σ)).inner (χ i x)
          (gradientFun ((X i).data.S.base.metric (S i + σ)) v (χ i x))
          (gradientFun ((X i).data.S.base.metric (S i + σ)) v (χ i x)) +
          ((X i).data.S.base.metric (S i + σ)).inner (χ i x)
          (gradientFun ((X i).data.S.base.metric (S i + σ)) w (χ i x))
          (gradientFun ((X i).data.S.base.metric (S i + σ)) w (χ i x)))

/-! ## Generic integral steps -/

/-- Translation of a set integral over an interval. -/
theorem setLIntegral_Icc_comp_add (T a b : ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ σ in Icc a b, f (T + σ) = ∫⁻ s in Icc (T + a) (T + b), f s := by
  have h := (measurePreserving_add_left (volume : Measure ℝ) T).setLIntegral_comp_preimage_emb
    (measurableEmbedding_addLeft T) f (Icc (T + a) (T + b))
  rw [preimage_const_add_Icc, add_sub_cancel_left, add_sub_cancel_left] at h
  exact h

section Generic
variable {α : Type*} [TopologicalSpace α] [CompactSpace α] [MeasurableSpace α] [BorelSpace α]

/-- A continuous function on a compact space is integrable against a finite measure. -/
theorem integrable_of_continuous_compact (μ : Measure α) [IsFiniteMeasure μ] {f : α → ℝ}
    (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- **Per-time Hessian bound.** For a probability measure, `0 ≤ h` and `a` continuous with
`∫ (a - 1)² ≤ b`: `∫⁻ (C h + ε a) ≤ C ∫⁻ h + ε (2 + b)`. -/
theorem lintegral_hess_gram_le (μ : Measure α) [IsProbabilityMeasure μ] {h a : α → ℝ}
    (hh : Continuous h) (ha : Continuous a) {C ε b : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hb : ∫ x, (a x - 1) ^ 2 ∂μ ≤ b) :
    ∫⁻ x, ENNReal.ofReal (C * h x + ε * a x) ∂μ ≤
      ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (h x) ∂μ + ENNReal.ofReal (ε * (2 + b)) := by
  have hq : Integrable (fun x => (a x - 1) ^ 2) μ :=
    integrable_of_continuous_compact μ ((ha.sub continuous_const).pow 2)
  have hq2 : Integrable (fun x => ε * (2 + (a x - 1) ^ 2)) μ :=
    ((integrable_const 2).add hq).const_mul ε
  have hpt : ∀ x, ENNReal.ofReal (C * h x + ε * a x) ≤
      ENNReal.ofReal (C * h x) + ENNReal.ofReal (ε * (2 + (a x - 1) ^ 2)) := by
    intro x
    refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
    have : a x ≤ 2 + (a x - 1) ^ 2 := by nlinarith [sq_nonneg (a x - 3 / 2)]
    nlinarith [mul_le_mul_of_nonneg_left this hε]
  have hint : ∫ x, ε * (2 + (a x - 1) ^ 2) ∂μ ≤ ε * (2 + b) := by
    rw [integral_const_mul, integral_add (integrable_const 2) hq, integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    exact mul_le_mul_of_nonneg_left (by linarith) hε
  have hmeas : Measurable fun x => ENNReal.ofReal (C * h x) :=
    (continuous_const.mul hh).measurable.ennreal_ofReal
  calc ∫⁻ x, ENNReal.ofReal (C * h x + ε * a x) ∂μ
      ≤ ∫⁻ x, (ENNReal.ofReal (C * h x) + ENNReal.ofReal (ε * (2 + (a x - 1) ^ 2))) ∂μ :=
        lintegral_mono hpt
    _ = ∫⁻ x, ENNReal.ofReal (C * h x) ∂μ +
          ∫⁻ x, ENNReal.ofReal (ε * (2 + (a x - 1) ^ 2)) ∂μ := lintegral_add_left hmeas _
    _ = ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (h x) ∂μ +
          ENNReal.ofReal (∫ x, ε * (2 + (a x - 1) ^ 2) ∂μ) := by
        congr 1
        · simp_rw [ENNReal.ofReal_mul hC]
          exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        · exact (ofReal_integral_eq_lintegral_ofReal hq2
            (Eventually.of_forall fun x => by positivity)).symm
    _ ≤ _ := by gcongr

/-- **Per-time Gram bound.** For a probability measure and continuous `e₁, e₂, e₃` with
`∫ eₖ² ≤ b`: `∫⁻ (2 e₁² + 2 ε² (8 + 4 e₂² + 4 e₃²)) ≤ 2 b + 2 ε² (8 + 8 b)`. -/
theorem lintegral_gram_sq_le (μ : Measure α) [IsProbabilityMeasure μ] {e₁ e₂ e₃ : α → ℝ}
    (h₁ : Continuous e₁) (h₂ : Continuous e₂) (h₃ : Continuous e₃) {ε b : ℝ}
    (hb₁ : ∫ x, e₁ x ^ 2 ∂μ ≤ b) (hb₂ : ∫ x, e₂ x ^ 2 ∂μ ≤ b) (hb₃ : ∫ x, e₃ x ^ 2 ∂μ ≤ b) :
    ∫⁻ x, ENNReal.ofReal (2 * e₁ x ^ 2 + 2 * ε ^ 2 * (8 + 4 * e₂ x ^ 2 + 4 * e₃ x ^ 2)) ∂μ ≤
      ENNReal.ofReal (2 * b + 2 * ε ^ 2 * (8 + 8 * b)) := by
  have i₁ : Integrable (fun x => e₁ x ^ 2) μ := integrable_of_continuous_compact μ (h₁.pow 2)
  have i₂ : Integrable (fun x => e₂ x ^ 2) μ := integrable_of_continuous_compact μ (h₂.pow 2)
  have i₃ : Integrable (fun x => e₃ x ^ 2) μ := integrable_of_continuous_compact μ (h₃.pow 2)
  have k1 : Integrable (fun x => 2 * e₁ x ^ 2) μ := i₁.const_mul 2
  have k2 : Integrable (fun x => 4 * e₂ x ^ 2) μ := i₂.const_mul 4
  have k3 : Integrable (fun x => 4 * e₃ x ^ 2) μ := i₃.const_mul 4
  have j1 : Integrable (fun x => (8 : ℝ) + 4 * e₂ x ^ 2) μ := (integrable_const 8).add k2
  have i₂₃ : Integrable (fun x => 8 + 4 * e₂ x ^ 2 + 4 * e₃ x ^ 2) μ := j1.add k3
  have k23 : Integrable (fun x => 2 * ε ^ 2 * (8 + 4 * e₂ x ^ 2 + 4 * e₃ x ^ 2)) μ :=
    i₂₃.const_mul _
  have hI : Integrable (fun x => 2 * e₁ x ^ 2 + 2 * ε ^ 2 * (8 + 4 * e₂ x ^ 2 + 4 * e₃ x ^ 2))
      μ := k1.add k23
  rw [← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun x => by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [integral_add k1 k23, integral_const_mul, integral_const_mul, integral_add j1 k3,
    integral_add (integrable_const 8) k2, integral_const]
  simp only [integral_const_mul, probReal_univ, smul_eq_mul, one_mul]
  have hε2 : 0 ≤ 2 * ε ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left (show 8 + 4 * ∫ x, e₂ x ^ 2 ∂μ + 4 * ∫ x, e₃ x ^ 2 ∂μ ≤
    8 + 8 * b by linarith) hε2]

end Generic

/-! ## Ellipticity of the charts -/

/-- **Ellipticity `1/2` of the pulled-back metrics** from the flat window convergence. -/
theorem eventually_chart_elliptic {X : ℕ → ClosedUnitRicciSource.{u} E} {S : ℕ → ℝ}
    {χ : ∀ i, E4 → (X i).data.M} {a b : ℝ} (hflat : FlatWindowConverges X S χ a b) (R : ℝ) :
    ∀ᶠ i in atTop, ∀ σ ∈ Icc a b, ∀ x ∈ closedBall (0 : E4) R, ∀ v : E4,
      1 / 2 * ‖v‖ ^ 2 ≤ ((X i).data.S.base.metric (S i + σ)).inner (χ i x)
        (mfderiv (𝓡 4) 𝓘(ℝ, E) (χ i) x v) (mfderiv (𝓡 4) 𝓘(ℝ, E) (χ i) x v) := by
  obtain ⟨k0, hk0⟩ := hflat (closedBall 0 R) (isCompact_closedBall 0 R) 0 (1 / 2)
    (by norm_num)
  filter_upwards [eventually_ge_atTop k0] with i hi σ hσ x hx v
  change 1 / 2 * ‖v‖ ^ 2 ≤ chartMetricFamily (X i).data.S.base.metric (S i) (χ i) (σ, x, v, v)
  by_cases hv : v = 0
  · subst hv
    have h0 := chartMetricFamily_smul (X i).data.S.base.metric (S i) (χ i) σ x 0 0 0 0
    rw [smul_zero, zero_mul, zero_mul] at h0
    rw [h0, norm_zero]
    norm_num
  · have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    set w := ‖v‖⁻¹ • v with hw
    have hwn : ‖w‖ = 1 := by
      rw [hw, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have hvw : ‖v‖ • w = v := by rw [hw, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    have hs := chartMetricFamily_smul (X i).data.S.base.metric (S i) (χ i) σ x w w ‖v‖ ‖v‖
    rw [hvw] at hs
    have hmem : ((σ, x, w, w) : ℝ × E4 × E4 × E4) ∈ Icc a b ×ˢ
        (closedBall (0 : E4) R ×ˢ (closedBall (0 : E4) 1 ×ˢ closedBall (0 : E4) 1)) :=
      ⟨hσ, hx, mem_closedBall_zero_iff.mpr hwn.le, mem_closedBall_zero_iff.mpr hwn.le⟩
    have hd : |chartMetricFamily (X i).data.S.base.metric (S i) (χ i) (σ, x, w, w) -
        inner ℝ w w| ≤ 1 / 2 := by
      have h := hk0 i hi 0 le_rfl _ hmem
      rw [mapDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
      exact h
    have hin : inner ℝ w w = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hwn, one_pow]
    rw [hin] at hd
    rw [hs]
    have hlo := (abs_le.1 hd).1
    nlinarith [sq_nonneg ‖v‖]

/-! ## Conjugate estimates of one row -/

/-- **The conjugate estimates of one row** (Prop 12.21 at the doubled tolerance `2δ` and a
fixed tolerance `ε₀ ≤ 1/16`). With `g` the row metric and `ν_s` the conjugate measure of the
supplied kernel based at `(P, T)`, on the window `[T - 1/8, T - ε₀]`:

* the space-time Hessian energy of each coordinate is at most `4 δ / ε₀`;
* at every time `ν_s` is a probability measure, the coordinates are smooth, the Hessian norms
  and Gram entries are continuous, and every Gram error has `∫ e² dν_s ≤ √(18 δ/ε₀) 3^{1/ε₀}`.
-/
theorem row_conjugate_estimates (X : ClosedUnitRicciSource.{u} E) {T δ ε₀ : ℝ} (P : X.data.M)
    (Y : Fin 2 → ℝ → X.data.M → ℝ) (hδ : 0 < δ) (hε₀ : 0 < ε₀) (hε₁ : ε₀ ≤ 1 / 16)
    (hδε : 2 * δ ≤ ε₀ ^ 2 / 32)
    (hreg : Icc (splittingStart T δ 1) (T + 100) ⊆ X.domain.regular)
    (hks : X.kernelStart ≤ splittingStart T δ 1) (hXt : T + 100 ≤ X.time)
    (hsplit : IsStrongSplittingMap X.data.S.base.metric X.kernel T δ 1 P Y) :
    (∀ j : Fin 2, ∫⁻ s in Icc (T - 1 / 8) (T - ε₀), ∫⁻ x, ENNReal.ofReal
        (normSq0S (X.data.S.base.metric s) x 2 (hessTensorAt (X.data.S.base.metric s) (Y j s) x))
        ∂conjugateKernelMeasure X.data.S.base.metric X.kernel T P s ≤
      ENNReal.ofReal (2 * (2 * δ) / ε₀)) ∧
    ∀ s ∈ Icc (T - 1 / 8) (T - ε₀),
      IsProbabilityMeasure (conjugateKernelMeasure X.data.S.base.metric X.kernel T P s) ∧
      (∀ j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (Y j s)) ∧
      (∀ j, Continuous fun x => normSq0S (X.data.S.base.metric s) x 2
        (hessTensorAt (X.data.S.base.metric s) (Y j s) x)) ∧
      (∀ a b, Continuous fun x => (X.data.S.base.metric s).inner x
        (gradientFun (X.data.S.base.metric s) (Y a s) x)
        (gradientFun (X.data.S.base.metric s) (Y b s) x)) ∧
      (∀ a b, ∫ x, ((X.data.S.base.metric s).inner x
        (gradientFun (X.data.S.base.metric s) (Y a s) x)
        (gradientFun (X.data.S.base.metric s) (Y b s) x) - if a = b then 1 else 0) ^ 2
          ∂conjugateKernelMeasure X.data.S.base.metric X.kernel T P s ≤
        Real.sqrt (9 * (2 * δ) / ε₀) * (3 : ℝ) ^ ε₀⁻¹) := by
  set g := X.data.S.base.metric with hgdef
  have hδ2 : 0 < 2 * δ := by positivity
  have hε2 : ε₀ ^ 2 / 32 ≤ ε₀ / 32 := by
    have : ε₀ ^ 2 ≤ ε₀ := by nlinarith
    linarith
  have hδε' : 2 * δ ≤ ε₀ / 32 := hδε.trans hε2
  have hinv : (2 * δ)⁻¹ < δ⁻¹ := inv_strictAnti₀ hδ (by linarith)
  have hinvε : ε₀⁻¹ ≤ (2 * δ)⁻¹ := inv_anti₀ hδ2 (by linarith)
  have h16 : (16 : ℝ) ≤ ε₀⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hε₀]
    linarith
  have hpos2 : 0 < (2 * δ)⁻¹ := inv_pos.mpr hδ2
  set c' := splittingStart T δ 1 with hc'
  set c := splittingStart T (2 * δ) 1 with hc
  set s₀ := splittingStart T ε₀ 1 with hs₀
  set s₁ := splittingEnd T ε₀ 1 with hs₁
  simp only [splittingStart, splittingEnd, one_pow, mul_one] at hc' hc hs₀ hs₁
  have hc'c : c' < c := by rw [hc', hc]; linarith
  have hcT : c < T := by rw [hc]; linarith
  have hcs₀ : c ≤ s₀ := by rw [hc, hs₀]; linarith
  have hs₀₁ : s₀ < s₁ := by rw [hs₀, hs₁]; linarith
  have hs₁T : s₁ < T := by rw [hs₁]; linarith
  have hend : splittingEnd T (2 * δ) 1 = T - 2 * δ := by
    simp only [splittingEnd, one_pow, mul_one]
  have hs₁e : s₁ ≤ splittingEnd T (2 * δ) 1 := by rw [hend, hs₁]; linarith
  have hregc' : Icc c' T ⊆ X.domain.regular :=
    (Icc_subset_Icc le_rfl (by linarith)).trans hreg
  have hregc : Icc c T ⊆ X.domain.regular := (Icc_subset_Icc hc'c.le le_rfl).trans hregc'
  have hgc' : MetricFamilyLocallySmoothOn g c' T :=
    X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hregc'
  have hgc : MetricFamilyLocallySmoothOn g c T :=
    X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hregc
  have hK : IsEvolvingHeatKernel g c T X.kernel :=
    X.isKernel.restrict_of_collar hgc' hks hc'c hcT (by linarith)
  have hsp : IsStrongSplittingMap g X.kernel T (2 * δ) 1 P Y := hsplit.mono hδ (by linarith)
  have hband : Icc c (splittingEnd T (2 * δ) 1) ⊆ Icc c T :=
    Icc_subset_Icc le_rfl (by rw [hend]; linarith)
  have hflowB : Ioo c (splittingEnd T (2 * δ) 1) ⊆ X.domain.regular :=
    Ioo_subset_Icc_self.trans (hband.trans hregc)
  have hflowT : Ioo c T ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hregc
  have hcarrier : Icc c (splittingEnd T (2 * δ) 1) ⊆ X.domain.carrier :=
    hband.trans (hregc.trans X.domain.regular_subset)
  have hε : ε₀ ∈ Ioo (0 : ℝ) 1 := ⟨hε₀, by linarith⟩
  have hW : Icc s₀ s₁ ⊆ Icc c T := Icc_subset_Icc hcs₀ hs₁T.le
  have hWb : Icc s₀ s₁ ⊆ Icc c (splittingEnd T (2 * δ) 1) := Icc_subset_Icc hcs₀ hs₁e
  have hwin : Icc (T - 1 / 8) (T - ε₀) ⊆ Icc s₀ s₁ :=
    Icc_subset_Icc (by rw [hs₀]; linarith) (by rw [hs₁])
  have hmetric : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × X.data.M => (⟨p.2, (g p.1).inner p.2⟩ : Bundle.TotalSpace
        (E →L[ℝ] E →L[ℝ] ℝ) (fun x => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ)))
      (Icc s₀ s₁ ×ˢ univ) := hgc.contMDiffOn.mono (prod_mono hW Subset.rfl)
  have hgm := X.data.isSolution.smoothMetric.metricTensor_cont.mono
    (hW.trans (hregc.trans X.domain.regular_subset))
  have hY : ∀ j, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (Y j))
      (Icc s₀ s₁ ×ˢ univ) := fun j => (hsp.smooth j).mono (prod_mono hWb Subset.rfl)
  have hHc : ∀ j, ContinuousOn (fun z : ℝ × X.data.M => normSq0S (g z.1) z.2 2
      (hessTensorAt (g z.1) (Y j z.1) z.2)) (Icc s₀ s₁ ×ˢ univ) := fun j =>
    hessTensorAt_normSq_family_continuousOn g (uniqueDiffOn_Icc hs₀₁) hmetric hgm (Y j) (hY j)
  have hGc : ∀ a b, ContinuousOn (fun z : ℝ × X.data.M => (g z.1).inner z.2
      (gradientFun (g z.1) (Y a z.1) z.2) (gradientFun (g z.1) (Y b z.1) z.2))
      (Icc s₀ s₁ ×ˢ univ) := fun a b =>
    gradient_inner_continuousOn_family g hmetric (Y a) (Y b) (hY a) (hY b)
  have hslice : ∀ {F : ℝ × X.data.M → ℝ}, ContinuousOn F (Icc s₀ s₁ ×ˢ univ) →
      ∀ s ∈ Icc s₀ s₁, Continuous fun x => F (s, x) := fun hF s hs =>
    hF.comp_continuous (continuous_const.prodMk continuous_id) fun _ => ⟨hs, mem_univ _⟩
  refine ⟨fun j => ?_, fun s hs => ⟨?_, fun j => ?_, fun j => hslice (hHc j) s (hwin hs),
    fun a b => hslice (hGc a b) s (hwin hs), fun a b => ?_⟩⟩
  · have hh := hsp.hessian_energy_le_on_epsilon_band X.data.isSolution hK hgc le_rfl le_rfl
      hflowB hcarrier hδ2 hε (by linarith) one_pos j
    refine lintegral_window_le_of_integral hs₀₁.le
      (fun t ht => ⟨by rw [hs₀] at *; linarith [ht.1], (hwin ht).2⟩) measurableSet_Icc
      (fun t ht => hK.isProbabilityMeasure_conjugate (hW ht).1 (hW ht).2 le_rfl P)
      (fun s x => normSq0S (g s) x 2 (hessTensorAt (g s) (Y j s) x))
      (fun s x => normSq0S (g s) x 2 (hessTensorAt (g s) (Y j s) x)) (hHc j)
      (fun _ _ => normSq0S_nonneg _ _ _ _) (fun _ _ => le_rfl)
      ((hK.continuousOn_conjugate_moving_integral hgc hcT le_rfl P hW
        (fun s x => normSq0S (g s) x 2 (hessTensorAt (g s) (Y j s) x)) (hHc j)).integrableOn_Icc)
      hh
  · exact hK.isProbabilityMeasure_conjugate (hW (hwin hs)).1 (hW (hwin hs)).2 le_rfl P
  · exact splitting_component_contMDiff (hsp.smooth j) (hWb (hwin hs))
  · have h2 : (2 : ℝ) ∈ Icc (1 : ℝ) ε₀⁻¹ := ⟨by norm_num, by linarith⟩
    have h := hsp.gram_rpow_integral_le_on_epsilon_band X.data.isSolution hK hgc le_rfl le_rfl
      hflowT hcarrier hδ2 hε (by linarith) one_pos (hwin hs) h2 a b
    refine le_of_eq_of_le (integral_congr_ae (Eventually.of_forall fun x => ?_)) h
    simp only [Real.rpow_two, sq_abs, hgdef]

/-! ## The assembly -/

/-- The pointwise Gram inequality: if `|E - G| ≤ ε (a + a')`, then
`(E - d)² ≤ 2 (G - d)² + 2 ε² (8 + 4 (a - 1)² + 4 (a' - 1)²)`. -/
theorem gram_sq_le_of_abs_le {E' G d a a' ε : ℝ} (h : |E' - G| ≤ ε * (a + a')) :
    (E' - d) ^ 2 ≤ 2 * (G - d) ^ 2 + 2 * ε ^ 2 * (8 + 4 * (a - 1) ^ 2 + 4 * (a' - 1) ^ 2) := by
  have h1 : (E' - G) ^ 2 ≤ (ε * (a + a')) ^ 2 := by
    rw [← sq_abs (E' - G)]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have h2 : (a + a') ^ 2 ≤ 8 + 4 * (a - 1) ^ 2 + 4 * (a' - 1) ^ 2 := by
    nlinarith [sq_nonneg (a - a'), sq_nonneg (a - 2), sq_nonneg (a' - 2)]
  have h3 : (ε * (a + a')) ^ 2 ≤ ε ^ 2 * (8 + 4 * (a - 1) ^ 2 + 4 * (a' - 1) ^ 2) := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left h2 (sq_nonneg ε)
  nlinarith [sq_nonneg (G - d - (E' - G))]

/-- **`CentredSplittingChartL2DecayStatement` over its two children.** -/
theorem centredSplittingChartL2Decay_of_children
    (hfloor : CentredChartKernelFloorStatement.{u} E)
    (hjet : CentredChartJetComparisonStatement.{u} E) :
    CentredSplittingChartL2DecayStatement.{u} E := by
  intro hdim _ A X _ y _ _ _ z p B δ _ hδ0 hδ hδ1 _ _ hreg hks hXt _ _ hent hrad hsplit _ _
    φ hφ U χ hch hflat η R hη j k
  set η' : ℝ := min η (1 / 16) with hη'def
  have hη' : 0 < η' := lt_min hη (by norm_num)
  have hη'1 : η' ≤ 1 / 16 := min_le_right _ _
  set W : Set ℝ := Icc (-1 / 8 : ℝ) (-η') with hWdef
  have hWsub : Icc (-1 / 8 : ℝ) (-η) ×ˢ ball (0 : E4) R ⊆ W ×ˢ ball (0 : E4) R :=
    prod_mono (Icc_subset_Icc le_rfl (neg_le_neg (min_le_left _ _))) Subset.rfl
  have hvolW : volume W ≤ ENNReal.ofReal (1 / 8) := by
    rw [hWdef, Real.volume_Icc]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  -- the two children
  obtain ⟨c₀, hc₀, hfl⟩ := hfloor hdim A X (fun i => (z i).time) p δ hδ0 hδ hδ1 hreg hks hXt
    hent hrad φ hφ U χ hch hflat η' R hη'
  obtain ⟨C, hC, ε, hε0, hεt, hjt⟩ := hjet hdim (fun i => X (φ i)) (fun i => (z (φ i)).time)
    (fun i => p (φ i)) U χ hch hflat R
  have hell := eventually_chart_elliptic hflat R
  have hδφ : Tendsto (fun i => δ (φ i)) atTop (𝓝 0) := hδ.comp hφ.tendsto_atTop
  have hsmall : ∀ᶠ i in atTop, 2 * δ (φ i) ≤ η' ^ 2 / 32 := by
    filter_upwards [hδφ.eventually (eventually_le_nhds (by positivity : (0 : ℝ) < η' ^ 2 / 64))]
      with i hi
    linarith
  -- the chart transfer
  set Cst : ℝ≥0∞ := chartAreaConst E (1 / 2) * (ENNReal.ofReal c₀)⁻¹ with hCstdef
  have hCst : Cst ≠ ⊤ := ENNReal.mul_ne_top (chartAreaConst_ne_top (by norm_num))
    (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hc₀).ne')
  have htr : ∀ᶠ i in atTop, ∀ σ ∈ W, ∀ f : (X (φ i)).data.M → ℝ≥0∞,
      ∫⁻ x in ball (0 : E4) R, f (χ i x) ≤ Cst * ∫⁻ y, f y
        ∂conjugateKernelMeasure (X (φ i)).data.S.base.metric (X (φ i)).kernel (z (φ i)).time
          (p (φ i)) ((z (φ i)).time + σ) := by
    filter_upwards [hch.2.1 _ (isCompact_closedBall (0 : E4) R), hell, hfl] with i hKU hel hfli
      σ hσ f
    have hK : IsCompact (χ i '' closedBall (0 : E4) R) :=
      (isCompact_closedBall _ _).image_of_continuousOn ((hch.2.2 i).1.continuousOn.mono hKU)
    have hlt : (z (φ i)).time + σ < (z (φ i)).time := by linarith [hσ.2]
    rw [conjugateKernelMeasure_of_lt _ _ hlt]
    calc ∫⁻ x in ball (0 : E4) R, f (χ i x)
        ≤ ∫⁻ x in closedBall (0 : E4) R, f (χ i x) := lintegral_mono_set ball_subset_closedBall
      _ ≤ chartAreaConst E (1 / 2) * ∫⁻ y in χ i '' closedBall (0 : E4) R, f y
            ∂riemannianVolumeMeasure 𝓘(ℝ, E) (X (φ i)).data.M
              ((X (φ i)).data.S.base.metric ((z (φ i)).time + σ)) :=
          setLIntegral_comp_le_chartAreaConst hdim (by norm_num) _ (χ i) (hch.1 i).1
            (isCompact_closedBall _ _) hKU ((hch.2.2 i).1.of_le (by exact_mod_cast le_top))
            ((hch.2.2 i).2.1.mono hKU)
            (fun x hx v => hel σ ⟨hσ.1, by linarith [hσ.2]⟩ x hx v) f
      _ ≤ chartAreaConst E (1 / 2) * ((ENNReal.ofReal c₀)⁻¹ * ∫⁻ y, f y
            ∂(sliceVolume (X (φ i)).data.S.base.metric ((z (φ i)).time + σ)).withDensity
              fun y => ENNReal.ofReal
                ((X (φ i)).kernel (p (φ i)) (z (φ i)).time y ((z (φ i)).time + σ))) := by
          gcongr
          exact setLIntegral_le_inv_mul_withDensity _ hK hc₀
            (by rintro _ ⟨x, hx, rfl⟩; exact hfli σ hσ x hx) f
      _ = _ := by rw [hCstdef, mul_assoc]
  -- the Gram tolerance
  set b : ℕ → ℝ := fun i => Real.sqrt (9 * (2 * δ (φ i)) / η') * (3 : ℝ) ^ η'⁻¹ with hbdef
  have hb : Tendsto b atTop (𝓝 0) := by
    have h := ((((hδφ.const_mul 2).const_mul 9).div_const η').sqrt).mul_const
      ((3 : ℝ) ^ η'⁻¹)
    simpa using h
  -- the Hessian bound
  have hHess : ∀ᶠ i in atTop,
      ∫⁻ q in W ×ˢ ball (0 : E4) R, ENNReal.ofReal (‖iteratedFDeriv ℝ 2
        (fun x => forwardChartCoord B y (fun i => (z i).time) p φ χ i j (q.1, x)) q.2‖ ^ 2) ≤
      Cst * ENNReal.ofReal C * ENNReal.ofReal (2 * (2 * δ (φ i)) / η') +
        Cst * ENNReal.ofReal (ε i * (2 + b i)) * ENNReal.ofReal (1 / 8) := by
    filter_upwards [hsmall, htr, hjt] with i hi htri hjti
    obtain ⟨hH, hs⟩ := row_conjugate_estimates (X (φ i)) (p (φ i))
      (centredCoords B y (fun i => (z i).time) p φ i) (hδ0 _) hη' hη'1 hi (hreg _) (hks _)
      (hXt _) (hsplit _)
    set Tt := (z (φ i)).time with hTt
    set g := (X (φ i)).data.S.base.metric with hg
    set Yc := centredCoords B y (fun i => (z i).time) p φ i with hYc
    let Hs : ℝ → ℝ≥0∞ := fun s => ∫⁻ y, ENNReal.ofReal
      (normSq0S (g s) y 2 (hessTensorAt (g s) (Yc j s) y))
      ∂conjugateKernelMeasure g (X (φ i)).kernel Tt (p (φ i)) s
    have hpt : ∀ σ ∈ W, ∫⁻ x in ball (0 : E4) R, ENNReal.ofReal
        (‖iteratedFDeriv ℝ 2 (fun x => Yc j (Tt + σ) (χ i x)) x‖ ^ 2) ≤
        Cst * ENNReal.ofReal C * Hs (Tt + σ) + Cst * ENNReal.ofReal (ε i * (2 + b i)) := by
      intro σ hσ
      have hsW : Tt + σ ∈ Icc (Tt - 1 / 8) (Tt - η') := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
      obtain ⟨hprob, hsm, hhc, hgc, hgb⟩ := hs _ hsW
      have hgb' : ∫ x, ((g (Tt + σ)).inner x (gradientFun (g (Tt + σ)) (Yc j (Tt + σ)) x)
          (gradientFun (g (Tt + σ)) (Yc j (Tt + σ)) x) - 1) ^ 2
          ∂conjugateKernelMeasure g (X (φ i)).kernel Tt (p (φ i)) (Tt + σ) ≤ b i := by
        simpa only [eq_self_iff_true, ite_true] using hgb j j
      calc ∫⁻ x in ball (0 : E4) R, ENNReal.ofReal
            (‖iteratedFDeriv ℝ 2 (fun x => Yc j (Tt + σ) (χ i x)) x‖ ^ 2)
          ≤ ∫⁻ x in ball (0 : E4) R, ENNReal.ofReal
              (C * normSq0S (g (Tt + σ)) (χ i x) 2 (hessTensorAt (g (Tt + σ)) (Yc j (Tt + σ))
                (χ i x)) + ε i * (g (Tt + σ)).inner (χ i x)
                (gradientFun (g (Tt + σ)) (Yc j (Tt + σ)) (χ i x))
                (gradientFun (g (Tt + σ)) (Yc j (Tt + σ)) (χ i x))) :=
            setLIntegral_mono' measurableSet_ball fun x hx => ENNReal.ofReal_le_ofReal
              (hjti σ ⟨hσ.1, by linarith [hσ.2]⟩ x hx _ _ (hsm j) (hsm j)).1
        _ ≤ Cst * ∫⁻ y, ENNReal.ofReal
              (C * normSq0S (g (Tt + σ)) y 2 (hessTensorAt (g (Tt + σ)) (Yc j (Tt + σ)) y) +
                ε i * (g (Tt + σ)).inner y (gradientFun (g (Tt + σ)) (Yc j (Tt + σ)) y)
                (gradientFun (g (Tt + σ)) (Yc j (Tt + σ)) y))
              ∂conjugateKernelMeasure g (X (φ i)).kernel Tt (p (φ i)) (Tt + σ) :=
            htri σ hσ fun y => ENNReal.ofReal
              (C * normSq0S (g (Tt + σ)) y 2 (hessTensorAt (g (Tt + σ)) (Yc j (Tt + σ)) y) +
                ε i * (g (Tt + σ)).inner y (gradientFun (g (Tt + σ)) (Yc j (Tt + σ)) y)
                (gradientFun (g (Tt + σ)) (Yc j (Tt + σ)) y))
        _ ≤ Cst * (ENNReal.ofReal C * Hs (Tt + σ) + ENNReal.ofReal (ε i * (2 + b i))) :=
            mul_le_mul_right (lintegral_hess_gram_le _ (hhc j) (hgc j j) hC (hε0 i) hgb') _
        _ = _ := by ring
    have hI : Icc (Tt + -1 / 8) (Tt + -η') = Icc (Tt - 1 / 8) (Tt - η') := by
      congr 1; ring
    have hHs : ∫⁻ σ in W, Hs (Tt + σ) ≤ ENNReal.ofReal (2 * (2 * δ (φ i)) / η') := by
      rw [hWdef, setLIntegral_Icc_comp_add, hI]
      exact hH j
    calc ∫⁻ q in W ×ˢ ball (0 : E4) R, ENNReal.ofReal (‖iteratedFDeriv ℝ 2
          (fun x => forwardChartCoord B y (fun i => (z i).time) p φ χ i j (q.1, x)) q.2‖ ^ 2)
        ≤ ∫⁻ σ in W, ∫⁻ x in ball (0 : E4) R, ENNReal.ofReal
            (‖iteratedFDeriv ℝ 2 (fun x => Yc j (Tt + σ) (χ i x)) x‖ ^ 2) :=
          setLIntegral_prod_le_iter W (ball (0 : E4) R) _
      _ ≤ ∫⁻ σ in W, (Cst * ENNReal.ofReal C * Hs (Tt + σ) +
            Cst * ENNReal.ofReal (ε i * (2 + b i))) :=
          setLIntegral_mono' measurableSet_Icc hpt
      _ = Cst * ENNReal.ofReal C * (∫⁻ σ in W, Hs (Tt + σ)) +
            Cst * ENNReal.ofReal (ε i * (2 + b i)) * volume W := by
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _
            (ENNReal.mul_ne_top hCst ENNReal.ofReal_ne_top), setLIntegral_const]
      _ ≤ _ := add_le_add (mul_le_mul_right hHs _) (mul_le_mul_right hvolW _)
  -- the Gram bound
  have hGram : ∀ᶠ i in atTop,
      ∫⁻ q in W ×ˢ ball (0 : E4) R, ENNReal.ofReal ((inner ℝ
        (gradient (fun x => forwardChartCoord B y (fun i => (z i).time) p φ χ i j (q.1, x)) q.2)
        (gradient (fun x => forwardChartCoord B y (fun i => (z i).time) p φ χ i k (q.1, x)) q.2) -
          (if j = k then 1 else 0)) ^ 2) ≤
      Cst * ENNReal.ofReal (2 * b i + 2 * ε i ^ 2 * (8 + 8 * b i)) * ENNReal.ofReal (1 / 8) := by
    filter_upwards [hsmall, htr, hjt] with i hi htri hjti
    obtain ⟨-, hs⟩ := row_conjugate_estimates (X (φ i)) (p (φ i))
      (centredCoords B y (fun i => (z i).time) p φ i) (hδ0 _) hη' hη'1 hi (hreg _) (hks _)
      (hXt _) (hsplit _)
    set Tt := (z (φ i)).time with hTt
    set g := (X (φ i)).data.S.base.metric with hg
    set Yc := centredCoords B y (fun i => (z i).time) p φ i with hYc
    have hpt : ∀ σ ∈ W, ∫⁻ x in ball (0 : E4) R, ENNReal.ofReal ((inner ℝ
        (gradient (fun x => Yc j (Tt + σ) (χ i x)) x)
        (gradient (fun x => Yc k (Tt + σ) (χ i x)) x) - (if j = k then 1 else 0)) ^ 2) ≤
        Cst * ENNReal.ofReal (2 * b i + 2 * ε i ^ 2 * (8 + 8 * b i)) := by
      intro σ hσ
      have hsW : Tt + σ ∈ Icc (Tt - 1 / 8) (Tt - η') := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
      obtain ⟨hprob, hsm, -, hgc, hgb⟩ := hs _ hsW
      set s := Tt + σ with hsdef
      let G : Fin 2 → Fin 2 → (X (φ i)).data.M → ℝ := fun a c x =>
        (g s).inner x (gradientFun (g s) (Yc a s) x) (gradientFun (g s) (Yc c s) x)
      have hjj : ∫ x, (G j j x - 1) ^ 2
          ∂conjugateKernelMeasure g (X (φ i)).kernel Tt (p (φ i)) s ≤ b i := by
        simpa only [eq_self_iff_true, ite_true] using hgb j j
      have hkk : ∫ x, (G k k x - 1) ^ 2
          ∂conjugateKernelMeasure g (X (φ i)).kernel Tt (p (φ i)) s ≤ b i := by
        simpa only [eq_self_iff_true, ite_true] using hgb k k
      calc ∫⁻ x in ball (0 : E4) R, ENNReal.ofReal ((inner ℝ
            (gradient (fun x => Yc j s (χ i x)) x)
            (gradient (fun x => Yc k s (χ i x)) x) - (if j = k then 1 else 0)) ^ 2)
          ≤ ∫⁻ x in ball (0 : E4) R, ENNReal.ofReal
              (2 * (G j k (χ i x) - if j = k then 1 else 0) ^ 2 + 2 * ε i ^ 2 *
                (8 + 4 * (G j j (χ i x) - 1) ^ 2 + 4 * (G k k (χ i x) - 1) ^ 2)) :=
            setLIntegral_mono' measurableSet_ball fun x hx => ENNReal.ofReal_le_ofReal
              (gram_sq_le_of_abs_le
                (hjti σ ⟨hσ.1, by linarith [hσ.2]⟩ x hx _ _ (hsm j) (hsm k)).2)
        _ ≤ Cst * ∫⁻ y, ENNReal.ofReal
              (2 * (G j k y - if j = k then 1 else 0) ^ 2 + 2 * ε i ^ 2 *
                (8 + 4 * (G j j y - 1) ^ 2 + 4 * (G k k y - 1) ^ 2))
              ∂conjugateKernelMeasure g (X (φ i)).kernel Tt (p (φ i)) s :=
            htri σ hσ fun y => ENNReal.ofReal
              (2 * (G j k y - if j = k then 1 else 0) ^ 2 + 2 * ε i ^ 2 *
                (8 + 4 * (G j j y - 1) ^ 2 + 4 * (G k k y - 1) ^ 2))
        _ ≤ _ := mul_le_mul_right (lintegral_gram_sq_le _ ((hgc j k).sub continuous_const)
              ((hgc j j).sub continuous_const) ((hgc k k).sub continuous_const) (hgb j k) hjj
              hkk) _
    calc ∫⁻ q in W ×ˢ ball (0 : E4) R, ENNReal.ofReal ((inner ℝ
          (gradient (fun x => forwardChartCoord B y (fun i => (z i).time) p φ χ i j (q.1, x)) q.2)
          (gradient (fun x => forwardChartCoord B y (fun i => (z i).time) p φ χ i k (q.1, x))
            q.2) - (if j = k then 1 else 0)) ^ 2)
        ≤ ∫⁻ σ in W, ∫⁻ x in ball (0 : E4) R, ENNReal.ofReal ((inner ℝ
            (gradient (fun x => Yc j (Tt + σ) (χ i x)) x)
            (gradient (fun x => Yc k (Tt + σ) (χ i x)) x) - (if j = k then 1 else 0)) ^ 2) :=
          setLIntegral_prod_le_iter W (ball (0 : E4) R) _
      _ ≤ ∫⁻ _ in W, Cst * ENNReal.ofReal (2 * b i + 2 * ε i ^ 2 * (8 + 8 * b i)) :=
          setLIntegral_mono' measurableSet_Icc hpt
      _ = Cst * ENNReal.ofReal (2 * b i + 2 * ε i ^ 2 * (8 + 8 * b i)) * volume W :=
          setLIntegral_const _ _
      _ ≤ _ := mul_le_mul_right hvolW _
  -- the limits
  have hr1 : Tendsto (fun i => ENNReal.ofReal (2 * (2 * δ (φ i)) / η')) atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal (((hδφ.const_mul 2).const_mul 2).div_const η')
    simpa using h
  have hr2 : Tendsto (fun i => ENNReal.ofReal (ε i * (2 + b i))) atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal (hεt.mul (tendsto_const_nhds.add hb) :
      Tendsto (fun i => ε i * (2 + b i)) atTop (𝓝 (0 * (2 + 0))))
    simpa using h
  have hr3 : Tendsto (fun i => ENNReal.ofReal (2 * b i + 2 * ε i ^ 2 * (8 + 8 * b i))) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun i => 2 * b i) atTop (𝓝 (2 * 0)) := hb.const_mul 2
    have h2 : Tendsto (fun i => 8 + 8 * b i) atTop (𝓝 (8 + 8 * 0)) :=
      (hb.const_mul 8).const_add 8
    have h3 : Tendsto (fun i => 2 * ε i ^ 2) atTop (𝓝 (2 * 0 ^ 2)) := (hεt.pow 2).const_mul 2
    have h4 : Tendsto (fun i => 2 * b i + 2 * ε i ^ 2 * (8 + 8 * b i)) atTop
        (𝓝 (2 * 0 + 2 * 0 ^ 2 * (8 + 8 * 0))) := h1.add (h3.mul h2)
    have h := ENNReal.tendsto_ofReal h4
    simpa using h
  have hU1 : Tendsto (fun i => Cst * ENNReal.ofReal C * ENNReal.ofReal (2 * (2 * δ (φ i)) / η') +
      Cst * ENNReal.ofReal (ε i * (2 + b i)) * ENNReal.ofReal (1 / 8)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun i => Cst * ENNReal.ofReal C * ENNReal.ofReal (2 * (2 * δ (φ i)) / η'))
        atTop (𝓝 (Cst * ENNReal.ofReal C * 0)) :=
      ENNReal.Tendsto.const_mul hr1 (Or.inr (ENNReal.mul_ne_top hCst ENNReal.ofReal_ne_top))
    have h2 : Tendsto (fun i => Cst * ENNReal.ofReal (ε i * (2 + b i))) atTop (𝓝 (Cst * 0)) :=
      ENNReal.Tendsto.const_mul hr2 (Or.inr hCst)
    have h3 : Tendsto (fun i => Cst * ENNReal.ofReal (ε i * (2 + b i)) * ENNReal.ofReal (1 / 8))
        atTop (𝓝 (Cst * 0 * ENNReal.ofReal (1 / 8))) :=
      ENNReal.Tendsto.mul_const h2 (Or.inr ENNReal.ofReal_ne_top)
    have h := h1.add h3
    simpa using h
  have hU2 : Tendsto (fun i => Cst * ENNReal.ofReal (2 * b i + 2 * ε i ^ 2 * (8 + 8 * b i)) *
      ENNReal.ofReal (1 / 8)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun i => Cst * ENNReal.ofReal (2 * b i + 2 * ε i ^ 2 * (8 + 8 * b i)))
        atTop (𝓝 (Cst * 0)) := ENNReal.Tendsto.const_mul hr3 (Or.inr hCst)
    have h : Tendsto (fun i => Cst * ENNReal.ofReal (2 * b i + 2 * ε i ^ 2 * (8 + 8 * b i)) *
        ENNReal.ofReal (1 / 8)) atTop (𝓝 (Cst * 0 * ENNReal.ofReal (1 / 8))) :=
      ENNReal.Tendsto.mul_const h2 (Or.inr ENNReal.ofReal_ne_top)
    simpa using h
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU1
    (Eventually.of_forall fun _ => zero_le) ?_,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU2
    (Eventually.of_forall fun _ => zero_le) ?_⟩
  · filter_upwards [hHess] with i hi
    exact (lintegral_mono_set hWsub).trans hi
  · filter_upwards [hGram] with i hi
    exact (lintegral_mono_set hWsub).trans hi

end RicciFlow.Bamler.Structure
