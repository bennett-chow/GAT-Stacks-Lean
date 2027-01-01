/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.HLimGenJetPointwise
import RicciFlow.Bamler.Structure.HLimGenFlatWindowLocalGeometry

/-! # hLim general-`n` port, row 10: the chart jet comparison in dimension `n`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`
(TeX lines 7095–7135). Plan `the project notes`, §2 row 10.

Add-only general-`n` sibling of `CentredChartJetComparisonStatement'`
(`CentredChartJetComparisonPrime.lean`) and of its proof `centredChartJetComparison'`
(`CentredChartJetComparisonProof.lean`). The off-route unprimed statement is not ported.

* `CentredChartJetComparisonStatementGen' E n`: the primed statement with the model `ℝⁿ`,
  `dim E = n`, and the vocabulary `CentredChartsRegularGen`, `FlatWindowConvergesGen`. Its
  shape (`∃ C`, `∃ ε`) is the n=4 shape, so at `n = 4` it is the primed statement
  (`centredChartJetComparisonStatementGen'_four`, `Iff.rfl`).
* `CentredChartJetComparisonConstStatementGen' E n`: the same, with the honest
  dimension-dependent constants explicit: Hessian constant `C = 32 n⁴`, gradient tolerance
  `9 n⁶ tᵢ`, Gram tolerance `2 tᵢ`, for one sequence `tᵢ → 0` (see
  `HLimGenJetPointwise.lean`; at `n = 4`, `32 · 4⁴ = 8192`, `9 · 4⁶ = 36864`).
* `centredChartJetComparisonConstGen'`, `centredChartJetComparisonGen'`: both proved, for
  every `n` (no `2 ≤ n` premise is needed: the proof never uses it).
* `centredChartJetComparison'_of_gen_four`: the n=4 primed statement from the general one.

No `hCharts`, Prop 17.3, Cor 17.2, Nash-transfer or `WorkingAssumptionStatement` input is used.
The n=4 files are unchanged.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology

universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

open ChartFormula

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The statements -/

variable (E) in
/-- **Row 10: chart jets against Riemannian jets on regular rows, in dimension `n`.** Sibling
of `CentredChartJetComparisonStatement'`, with `Fin 4` replaced by `Fin n` and
`Module.finrank ℝ E = 4` by `Module.finrank ℝ E = n`. Under flat window convergence of the
pulled-back metrics on `[-1/8, 1/8]`, for every `R` there are `C ≥ 0` and `εᵢ → 0`, `εᵢ ≥ 0`,
such that eventually, at every `σ ∈ [-1/8, 1/8]`, `x ∈ B(0, R)` and for all smooth `v, w`:
`‖D²(v ∘ χᵢ)(x)‖² ≤ C |∇²v|²_g(y) + εᵢ |∇v|²_g(y)` and
`|⟪∇(v ∘ χᵢ), ∇(w ∘ χᵢ)⟫(x) - g(∇v, ∇w)(y)| ≤ εᵢ (|∇v|²_g(y) + |∇w|²_g(y))`. Proved by
`centredChartJetComparisonGen'`, with `C = 32 n⁴`. -/
def CentredChartJetComparisonStatementGen' (n : ℕ) : Prop :=
  Module.finrank ℝ E = n →
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (S : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (χ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  (∀ i, Icc (S i - 1) (S i + 1) ⊆ (X i).domain.regular) →
  CentredChartsRegularGen X n p U χ → FlatWindowConvergesGen X n S χ (-1 / 8) (1 / 8) →
  ∀ R : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∃ ε : ℕ → ℝ, (∀ i, 0 ≤ ε i) ∧ Tendsto ε atTop (𝓝 0) ∧
    ∀ᶠ i in atTop, ∀ σ ∈ Icc (-1 / 8 : ℝ) (1 / 8), ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R,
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

variable (E) in
/-- **Row 10 with explicit constants.** As `CentredChartJetComparisonStatementGen'`, with the
honest `n`-dependent constants: one sequence `tᵢ → 0`, `tᵢ ≥ 0`, with
`‖D²(v ∘ χᵢ)(x)‖² ≤ 32 n⁴ |∇²v|² + 9 n⁶ tᵢ |∇v|²` and Gram defect at most
`2 tᵢ (|∇v|² + |∇w|²)`. At `n = 4` the constants are the `8192`, `36864` of the n=4 proof. -/
def CentredChartJetComparisonConstStatementGen' (n : ℕ) : Prop :=
  Module.finrank ℝ E = n →
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (S : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (χ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  (∀ i, Icc (S i - 1) (S i + 1) ⊆ (X i).domain.regular) →
  CentredChartsRegularGen X n p U χ → FlatWindowConvergesGen X n S χ (-1 / 8) (1 / 8) →
  ∀ R : ℝ, ∃ t : ℕ → ℝ, (∀ i, 0 ≤ t i) ∧ Tendsto t atTop (𝓝 0) ∧
    ∀ᶠ i in atTop, ∀ σ ∈ Icc (-1 / 8 : ℝ) (1 / 8), ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R,
      ∀ v w : (X i).data.M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ v →
        ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ w →
      ‖iteratedFDeriv ℝ 2 (fun x => v (χ i x)) x‖ ^ 2 ≤
          32 * (n : ℝ) ^ 4 * normSq0S ((X i).data.S.base.metric (S i + σ)) (χ i x) 2
            (hessTensorAt ((X i).data.S.base.metric (S i + σ)) v (χ i x)) +
        9 * (n : ℝ) ^ 6 * t i * ((X i).data.S.base.metric (S i + σ)).inner (χ i x)
          (gradientFun ((X i).data.S.base.metric (S i + σ)) v (χ i x))
          (gradientFun ((X i).data.S.base.metric (S i + σ)) v (χ i x)) ∧
      |inner ℝ (gradient (fun x => v (χ i x)) x) (gradient (fun x => w (χ i x)) x) -
          ((X i).data.S.base.metric (S i + σ)).inner (χ i x)
            (gradientFun ((X i).data.S.base.metric (S i + σ)) v (χ i x))
            (gradientFun ((X i).data.S.base.metric (S i + σ)) w (χ i x))| ≤
        2 * t i * (((X i).data.S.base.metric (S i + σ)).inner (χ i x)
          (gradientFun ((X i).data.S.base.metric (S i + σ)) v (χ i x))
          (gradientFun ((X i).data.S.base.metric (S i + σ)) v (χ i x)) +
          ((X i).data.S.base.metric (S i + σ)).inner (χ i x)
          (gradientFun ((X i).data.S.base.metric (S i + σ)) w (χ i x))
          (gradientFun ((X i).data.S.base.metric (S i + σ)) w (χ i x)))

/-- At `n = 4` the Gen statement is the primed n=4 statement. -/
theorem centredChartJetComparisonStatementGen'_four :
    CentredChartJetComparisonStatementGen'.{u} E 4 ↔
      CentredChartJetComparisonStatement'.{u} E :=
  Iff.rfl

/-! ## The window bounds on regular rows -/

/-- A bilinear form within `t` of the inner product on the unit balls of `ℝⁿ` is within
`t |u| |w|` everywhere (sibling of `abs_bilin_sub_inner_le`). -/
theorem abs_bilin_sub_inner_leGen {n : ℕ}
    {T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} {t : ℝ}
    (h : ∀ u w : EuclideanSpace ℝ (Fin n), ‖u‖ ≤ 1 → ‖w‖ ≤ 1 → |T u w - inner ℝ u w| ≤ t)
    (u w : EuclideanSpace ℝ (Fin n)) :
    |T u w - inner ℝ u w| ≤ t * (‖u‖ * ‖w‖) := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hu' : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hw' : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hnu : ‖‖u‖⁻¹ • u‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu'.ne']
  have hnw : ‖‖w‖⁻¹ • w‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw'.ne']
  have k := h (‖u‖⁻¹ • u) (‖w‖⁻¹ • w) hnu.le hnw.le
  have e : T (‖u‖⁻¹ • u) (‖w‖⁻¹ • w) - inner ℝ (‖u‖⁻¹ • u) (‖w‖⁻¹ • w) =
      ‖u‖⁻¹ * ‖w‖⁻¹ * (T u w - inner ℝ u w) := by
    simp only [map_smul, _root_.smul_apply, smul_eq_mul, real_inner_smul_left,
      real_inner_smul_right]
    ring
  rw [e, abs_mul, abs_of_pos (by positivity)] at k
  have hab : ‖u‖ * ‖w‖ * (‖u‖⁻¹ * ‖w‖⁻¹) = 1 := by
    rw [mul_mul_mul_comm, mul_inv_cancel₀ hu'.ne', mul_inv_cancel₀ hw'.ne', one_mul]
  calc |T u w - inner ℝ u w| = ‖u‖ * ‖w‖ * (‖u‖⁻¹ * ‖w‖⁻¹) * |T u w - inner ℝ u w| := by
        rw [hab, one_mul]
    _ = ‖u‖ * ‖w‖ * (‖u‖⁻¹ * ‖w‖⁻¹ * |T u w - inner ℝ u w|) := by ring
    _ ≤ ‖u‖ * ‖w‖ * t := mul_le_mul_of_nonneg_left k (by positivity)
    _ = t * (‖u‖ * ‖w‖) := by ring

/-- **Uniform jet bounds of the pulled-back metrics on regular rows, in dimension `n`**
(sibling of `eventually_flat_jet_bounds`). Eventually, at every slice `σ ∈ [-1/8, 1/8]` and
point of `B̄(0, R)`, the pulled-back metric is `t`-close to the Euclidean one as a bilinear
form and its first chart derivatives are bounded by `t`. -/
theorem eventually_flat_jet_boundsGen {n : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
    {S : ℕ → ℝ} {p : ∀ i, (X i).data.M} {U : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {χ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M}
    (hreg : ∀ i, Icc (S i - 1) (S i + 1) ⊆ (X i).domain.regular)
    (hch : CentredChartsRegularGen X n p U χ)
    (hflat : FlatWindowConvergesGen X n S χ (-1 / 8) (1 / 8)) (R : ℝ) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ i in atTop, closedBall (0 : EuclideanSpace ℝ (Fin n)) R ⊆ U i ∧
      ∀ σ ∈ Icc (-1 / 8 : ℝ) (1 / 8), ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
        (∀ u w : EuclideanSpace ℝ (Fin n),
          |pullbackMetricCoefficients ((X i).data.S.base.metric (S i + σ)) (χ i) x
            u w - inner ℝ u w| ≤ t * (‖u‖ * ‖w‖)) ∧
        ∀ l a b : Fin n, |fderiv ℝ (pullbackMetricCoefficients
            ((X i).data.S.base.metric (S i + σ)) (χ i)) x (basisVec l) (basisVec a)
            (basisVec b)| ≤ t := by
  obtain ⟨k0, hk0⟩ := hflat (closedBall 0 R) (isCompact_closedBall 0 R) 1 t ht
  filter_upwards [eventually_ge_atTop k0,
    hch.2.1 _ (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R)] with i hi hKU
  refine ⟨hKU, fun σ hσ x hx => ⟨?_, ?_⟩⟩
  · intro u w
    refine abs_bilin_sub_inner_leGen (fun u w hu hw => ?_) u w
    have h := hk0 i hi 0 (Nat.zero_le _) (σ, x, u, w)
      ⟨hσ, hx, mem_closedBall_zero_iff.2 hu, mem_closedBall_zero_iff.2 hw⟩
    unfold mapDerivNorm at h
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    exact h
  · intro l a b
    set Bf := pullbackMetricCoefficients ((X i).data.S.base.metric (S i + σ)) (χ i) with hBf
    have hmem : ((σ, x, basisVec a, basisVec b) : ℝ × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∈
        Ioo (-1 : ℝ) 1 ×ˢ (U i ×ˢ univ) :=
      ⟨⟨by linarith [hσ.1], by linarith [hσ.2]⟩, hKU hx, mem_univ _⟩
    have hs := RicciFlow.Analysis.Calculus.norm_iteratedFDeriv_slice_le
      (isOpen_Ioo.prod ((hch.1 i).1.prod isOpen_univ)) (flatDefect_contDiffOnGen hreg hch i)
      σ (basisVec a) (basisVec b) x hmem 1
    have h := hk0 i hi 1 le_rfl (σ, x, basisVec a, basisVec b)
      ⟨hσ, hx, by simp, by simp⟩
    unfold mapDerivNorm at h
    have h2 := hs.trans h
    rw [norm_iteratedFDeriv_one] at h2
    change ‖fderiv ℝ (fun z => Bf z (basisVec a) (basisVec b) -
      inner ℝ (basisVec a) (basisVec b)) x‖ ≤ t at h2
    have hB : DifferentiableAt ℝ Bf x :=
      ((contDiffOn_pullback_metric_coefficients _ (hch.1 i).1 (hch.2.2 i).1).contDiffAt
        ((hch.1 i).1.mem_nhds (hKU hx))).differentiableAt (by simp)
    have hfd := ((hB.hasFDerivAt.clm_apply (hasFDerivAt_const (basisVec a) x)).clm_apply
      (hasFDerivAt_const (basisVec b) x)).sub_const (inner ℝ (basisVec a) (basisVec b))
    have heq : fderiv ℝ (fun z => Bf z (basisVec a) (basisVec b) -
        inner ℝ (basisVec a) (basisVec b)) x (basisVec l) =
          fderiv ℝ Bf x (basisVec l) (basisVec a) (basisVec b) := by
      rw [hfd.fderiv]
      simp
    rw [← heq, ← Real.norm_eq_abs]
    calc ‖fderiv ℝ (fun z => Bf z (basisVec a) (basisVec b) -
          inner ℝ (basisVec a) (basisVec b)) x (basisVec l)‖
        ≤ ‖fderiv ℝ (fun z => Bf z (basisVec a) (basisVec b) -
          inner ℝ (basisVec a) (basisVec b)) x‖ * ‖basisVec l‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ t := by
          have hn : ‖(basisVec l : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
          rw [hn, mul_one]
          exact h2

/-! ## Assembly -/

/-- **`CentredChartJetComparisonConstStatementGen'`, proved** (every `n`). -/
theorem centredChartJetComparisonConstGen' (n : ℕ) :
    CentredChartJetComparisonConstStatementGen'.{u} E n := by
  intro hdim X S p U χ hreg hch hflat R
  have hstep : ∀ k : ℕ, ∀ᶠ i in atTop, closedBall (0 : EuclideanSpace ℝ (Fin n)) R ⊆ U i ∧
      ∀ σ ∈ Icc (-1 / 8 : ℝ) (1 / 8), ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
        (∀ u w : EuclideanSpace ℝ (Fin n),
          |pullbackMetricCoefficients ((X i).data.S.base.metric (S i + σ)) (χ i) x
            u w - inner ℝ u w| ≤ 1 / ((k : ℝ) + 4) * (‖u‖ * ‖w‖)) ∧
        ∀ l a b : Fin n, |fderiv ℝ (pullbackMetricCoefficients
            ((X i).data.S.base.metric (S i + σ)) (χ i)) x (basisVec l) (basisVec a)
            (basisVec b)| ≤ 1 / ((k : ℝ) + 4) :=
    fun k => eventually_flat_jet_boundsGen hreg hch hflat R (by positivity)
  obtain ⟨j, hj, hev⟩ := Filter.exists_tendsto_atTop_eventually_diagonal hstep
  refine ⟨fun i => 1 / ((j i : ℝ) + 4), fun i => by positivity, ?_, ?_⟩
  · have h1 : Tendsto (fun i => (j i : ℝ) + 4) atTop atTop :=
      tendsto_atTop_add_const_right _ 4 (tendsto_natCast_atTop_atTop.comp hj)
    exact tendsto_const_nhds.div_atTop h1
  · filter_upwards [hev] with i hi σ hσ x hx v w hv hw
    have hxK : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R := ball_subset_closedBall hx
    obtain ⟨hKU, hb⟩ := hi
    obtain ⟨h0, h1⟩ := hb σ hσ x hxK
    have hΨ : ContMDiffAt (𝓡 n) 𝓘(ℝ, E) ∞ (χ i) x :=
      (hch.2.2 i).1.contMDiffAt ((hch.1 i).1.mem_nhds (hKU hxK))
    have he1 : 1 / ((j i : ℝ) + 4) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num)
        (by linarith [(Nat.cast_nonneg (j i) : (0 : ℝ) ≤ j i)])
    exact chartJetComparisonGen_pointwise hdim ((X i).data.S.base.metric (S i + σ)) hΨ
      (by positivity) he1 h0 h1 hv hw

/-- **`CentredChartJetComparisonStatementGen'`, proved** (every `n`), with `C = 32 n⁴` and
`εᵢ = (9 n⁶ + 2) tᵢ`. -/
theorem centredChartJetComparisonGen' (n : ℕ) :
    CentredChartJetComparisonStatementGen'.{u} E n := by
  intro hdim X S p U χ hreg hch hflat R
  obtain ⟨t, ht0, htt, hev⟩ := centredChartJetComparisonConstGen' n hdim X S p U χ hreg hch
    hflat R
  have hn6 : (0 : ℝ) ≤ 9 * (n : ℝ) ^ 6 := by positivity
  refine ⟨32 * (n : ℝ) ^ 4, by positivity, fun i => (9 * (n : ℝ) ^ 6 + 2) * t i,
    fun i => mul_nonneg (by positivity) (ht0 i), ?_, ?_⟩
  · simpa using htt.const_mul (9 * (n : ℝ) ^ 6 + 2)
  · filter_upwards [hev] with i hi σ hσ x hx v w hv hw
    obtain ⟨hH, hG⟩ := hi σ hσ x hx v w hv hw
    set g := (X i).data.S.base.metric (S i + σ) with hg
    have hnn : ∀ u : TangentSpace 𝓘(ℝ, E) (χ i x), 0 ≤ g.inner (χ i x) u u := fun u => by
      rcases eq_or_ne u 0 with rfl | hu
      · simp
      · exact (g.pos _ u hu).le
    have hv0 := hnn (gradientFun g v (χ i x))
    have hw0 := hnn (gradientFun g w (χ i x))
    have hti := ht0 i
    refine ⟨hH.trans ?_, hG.trans ?_⟩
    · have : 9 * (n : ℝ) ^ 6 * t i * g.inner (χ i x) (gradientFun g v (χ i x))
          (gradientFun g v (χ i x)) ≤ (9 * (n : ℝ) ^ 6 + 2) * t i *
          g.inner (χ i x) (gradientFun g v (χ i x)) (gradientFun g v (χ i x)) := by
        have := mul_nonneg hti hv0
        nlinarith
      linarith
    · have hs := mul_nonneg hti (add_nonneg hv0 hw0)
      nlinarith

/-- **The n=4 primed statement from the general one.** -/
theorem centredChartJetComparison'_of_gen_four : CentredChartJetComparisonStatement'.{u} E :=
  centredChartJetComparisonStatementGen'_four.1 (centredChartJetComparisonGen' 4)

end RicciFlow.Bamler.Structure
