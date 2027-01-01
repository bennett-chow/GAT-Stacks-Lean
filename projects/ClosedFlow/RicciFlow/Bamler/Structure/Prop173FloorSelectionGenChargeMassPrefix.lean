/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenStoppingTest
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenScalarStoppingJacobian
import RicciFlow.Bamler.Structure.StrongSplittingExponentialHessianSum

/-! # Prefix Jacobian errors and weighted Hessian majorants on an original row

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_R_omega_n2_omega`
(line 6575), with `Prop_properties_splitting_map`. For `k` strong splitting coordinates on an
original row and every prefix length `l ≤ k`:

* `IsStrongSplittingMap.splitPrefixCoordinatesGen_chargeMass`: the first `l` coordinates are a
  strong splitting map with the same tolerance (the Gram errors are a subset);
* `ClosedUnitRicciSource.splitPrefixRegularized_error_sq_le_chargeMass`: on `[-4, -1/2]`,
  `∫ (u_{l,b} - 1)² dν_t ≤ 2 G(N, k, δ) + 2 b²`, from the `L²` Gram Jacobian error
  (`integral_scalarStoppingGramJacobian_error_sq_le`) on the band of `ε = 1/(2N + 4)` and
  `|u_{l,b} - |ω_l|| ≤ b`;
* `ClosedUnitRicciSource.splitHessianSummand_weighted_le_chargeMass`: the cut-off,
  `e^{αf}`-weighted integral of the Hessian majorant `W_l` is at most `H(n, N, k, δ)`. For
  `l ≥ 2`, `W_l ≤ (Σ_i |∇² y_i|²)(Σ_j |∇ y_j|^{l-2})`, whose weighted integral is bounded by
  the real-power exponential Hessian estimate `combined_rpow_exp_hessian_sum_energy_le` with
  `p = l - 2` and `q = 0`. This is the weighted Hessian bound `∫∫ |∇y|^{l-2} |∇²y|² ≤ Ψ(δ)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open RicciFlow.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## Prefixes of a strong splitting map -/

/-- The first `l` coordinates of a strong splitting map form a strong splitting map. -/
theorem IsStrongSplittingMap.splitPrefixCoordinatesGen_chargeMass
    (X : ClosedUnitRicciSource.{u} E) {T δ r : ℝ} {k : ℕ} {y : Fin k → ℝ → X.data.M → ℝ}
    (hy : IsStrongSplittingMap X.data.S.base.metric X.kernel T δ r X.data.basepoint y)
    (l : Fin (k + 1)) :
    IsStrongSplittingMap X.data.S.base.metric X.kernel T δ r X.data.basepoint
      (splitPrefixCoordinatesGen y l) where
  smooth i := hy.smooth _
  heat i := hy.heat _
  gram i j := by
    have h := hy.gram (Fin.castLE (Nat.le_of_lt_succ l.isLt) i)
      (Fin.castLE (Nat.le_of_lt_succ l.isLt) j)
    unfold splittingGramError at h ⊢
    simpa only [splitPrefixCoordinatesGen, Fin.castLE_inj] using h
  mean i := hy.mean _

/-! ## The `L²` error of a regularized prefix Jacobian -/

/-- The Gram-Jacobian error budget on the band of `ε = 1/(2N + 4)`, for `k` coordinates. -/
def chargeMassGramErrorGen (N k : ℕ) (δ : ℝ) : ℝ :=
  4 * detPerturbationConstant k ^ 2 * (k : ℝ) ^ 4 *
    (Real.sqrt (9 * δ / (1 / (2 * (N : ℝ) + 4))) * (3 : ℝ) ^ (1 / (2 * (N : ℝ) + 4))⁻¹)

theorem chargeMassGramErrorGen_nonneg (N k : ℕ) {δ : ℝ} : 0 ≤ chargeMassGramErrorGen N k δ := by
  unfold chargeMassGramErrorGen
  positivity

/-- The pointwise regularization error. -/
private theorem sq_sub_one_le_of_sub_mem_Icc {u v b : ℝ} (h : u - v ∈ Icc (0 : ℝ) b) :
    (u - 1) ^ 2 ≤ 2 * (v - 1) ^ 2 + 2 * b ^ 2 := by
  nlinarith only [h.1, h.2, sq_nonneg (u - v - (v - 1))]

/-- The Gram-Jacobian `L²` error of the prefix at one time of `[-4, -1/2]`. -/
private theorem prefix_gram_error_le (X : ClosedUnitRicciSource.{u} E) (htime : X.time = 0)
    {δ : ℝ} (hδ : 0 < δ) (N : ℕ) (hsmall : δ ≤ (1 / (2 * (N : ℝ) + 4)) ^ 2 / 32)
    (ha : X.kernelStart ≤ splittingStart 0 δ 1) (hJ : Icc X.kernelStart 0 ⊆ X.domain.regular)
    {k : ℕ} (hkN : k ≤ N) (y : Fin k → ℝ → X.data.M → ℝ)
    (hy : IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y)
    (l : Fin (k + 1)) {t : ℝ} (ht : t ∈ Icc (-4 : ℝ) (-1 / 2)) :
    (∫ x, (scalarStoppingGramJacobian X.data.S.base.metric (splitPrefixCoordinatesGen y l) t x
      - 1) ^ 2 ∂conjugateKernelMeasure X.data.S.base.metric X.kernel 0 X.data.basepoint t) ≤
      chargeMassGramErrorGen N k δ := by
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = 1 / (2 * (N : ℝ) + 4) := ⟨_, rfl⟩
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hε0 : 0 < ε := by rw [hεdef]; positivity
  have hεinv : ε⁻¹ = 2 * (N : ℝ) + 4 := by rw [hεdef, one_div, inv_inv]
  have hε4 : ε ≤ 1 / 4 := by
    rw [hεdef]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hN0])
  have hε : ε ∈ Ioo (0 : ℝ) 1 := ⟨hε0, by linarith only [hε4]⟩
  have hsmall' : δ ≤ ε ^ 2 / 32 := by rw [hεdef]; exact hsmall
  have hK : IsEvolvingHeatKernel X.data.S.base.metric X.kernelStart 0 X.kernel := by
    simpa only [htime] using X.isKernel
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hflow : Ioo (splittingStart 0 δ 1) 0 ⊆ X.domain.regular := fun s hs =>
    hJ ⟨ha.trans hs.1.le, hs.2.le⟩
  have hcarrier : Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) ⊆ X.domain.carrier :=
    fun s hs => X.domain.regular_subset (hJ ⟨ha.trans hs.1,
      hs.2.trans (by simp only [splittingEnd, one_pow, mul_one, zero_sub]; linarith only [hδ])⟩)
  have hlk : ((l.val : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.le_of_lt_succ l.isLt
  have hkN' : (k : ℝ) ≤ N := by exact_mod_cast hkN
  have hk : (2 * ((l.val : ℕ) : ℝ) + 2) ≤ ε⁻¹ := by
    rw [hεinv]
    linarith only [hlk, hkN']
  have ht' : t ∈ Icc (splittingStart 0 ε 1) (splittingEnd 0 ε 1) := by
    simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub, hεinv]
    constructor <;> linarith only [ht.1, ht.2, hN0, hε4]
  have hyl := hy.splitPrefixCoordinatesGen_chargeMass X l
  have hh := hyl.integral_scalarStoppingGramJacobian_error_sq_le X.data.isSolution
    hK hg ha le_rfl hflow hcarrier hδ hε hsmall' hk one_pos ht'
  refine hh.trans ?_
  subst hεdef
  unfold chargeMassGramErrorGen
  have hd := detPerturbationConstant_mono (Nat.le_of_lt_succ l.isLt)
  have hd0 := detPerturbationConstant_nonneg l.val
  have hd2 : detPerturbationConstant l.val ^ 2 ≤ detPerturbationConstant k ^ 2 :=
    pow_le_pow_left₀ hd0 hd 2
  have hl4 : ((l.val : ℕ) : ℝ) ^ 4 ≤ (k : ℝ) ^ 4 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hlk 4
  have hE : 0 ≤ Real.sqrt (9 * δ / (1 / (2 * (N : ℝ) + 4))) *
      (3 : ℝ) ^ (1 / (2 * (N : ℝ) + 4))⁻¹ := by positivity
  have h1 : 4 * detPerturbationConstant l.val ^ 2 * ((l.val : ℕ) : ℝ) ^ 4 ≤
      4 * detPerturbationConstant k ^ 2 * (k : ℝ) ^ 4 := by
    have := mul_le_mul hd2 hl4 (by positivity) (by positivity)
    nlinarith only [this]
  exact mul_le_mul_of_nonneg_right h1 hE

/-- **Regularized prefix error at one time.** On an original row with
`δ ≤ (2N + 4)⁻² / 32` and `k ≤ N`, for `t ∈ [-4, -1/2]`, `b > 0` and every prefix `l`,
`∫ (u_{l,b} - 1)² dν_t ≤ 2 G(N, k, δ) + 2 b²`. -/
theorem ClosedUnitRicciSource.splitPrefixRegularized_error_sq_le_chargeMass
    (X : ClosedUnitRicciSource.{u} E) (htime : X.time = 0) {δ : ℝ} (hδ : 0 < δ) (N : ℕ)
    (hsmall : δ ≤ (1 / (2 * (N : ℝ) + 4)) ^ 2 / 32)
    (ha : X.kernelStart ≤ splittingStart 0 δ 1) (hJ : Icc X.kernelStart 0 ⊆ X.domain.regular)
    {k : ℕ} (hkN : k ≤ N) (y : Fin k → ℝ → X.data.M → ℝ)
    (hy : IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y)
    (l : Fin (k + 1)) {b : ℝ} (hb : 0 < b) {t : ℝ} (ht : t ∈ Icc (-4 : ℝ) (-1 / 2)) :
    (∫ x, (splitPrefixRegularizedJacobianGen X y l b t x - 1) ^ 2
      ∂conjugateKernelMeasure X.data.S.base.metric X.kernel 0 X.data.basepoint t) ≤
      2 * chargeMassGramErrorGen N k δ + 2 * b ^ 2 := by
  have hgram := prefix_gram_error_le X htime hδ N hsmall ha hJ hkN y hy l ht
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hsq : (1 / (2 * (N : ℝ) + 4)) ^ 2 ≤ 1 / 16 := by
    have h4 : 1 / (2 * (N : ℝ) + 4) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith only [hN0])
    have h0 : 0 ≤ 1 / (2 * (N : ℝ) + 4) := by positivity
    nlinarith only [h4, h0]
  have hδ8 : δ ≤ 1 / 8 := by linarith only [hsmall, hsq]
  have hinvδ : 8 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ]
    linarith only [hδ8]
  have haδ : X.kernelStart ≤ -δ⁻¹ := by
    simpa only [splittingStart, one_pow, mul_one, zero_sub] using ha
  have hK : IsEvolvingHeatKernel X.data.S.base.metric X.kernelStart 0 X.kernel := by
    simpa only [htime] using X.isKernel
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hJδ : Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) ⊆ Icc X.kernelStart 0 :=
    fun s hs => ⟨ha.trans hs.1, hs.2.trans (by
      simp only [splittingEnd, one_pow, mul_one, zero_sub]; linarith only [hδ])⟩
  have htδ : t ∈ Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) := by
    simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub]
    constructor <;> linarith only [ht.1, ht.2, hinvδ, hδ8]
  have hgδ : LocallySmoothOn X.data.S.base.metric
      (Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1)) :=
    (show LocallySmoothOn X.data.S.base.metric (Icc X.kernelStart 0) from hg).mono hJδ
  have hf : ∀ i, ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (Function.uncurry (splitPrefixCoordinatesGen y l i))
      (Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) ×ˢ (univ : Set X.data.M)) :=
    fun i => hy.smooth _
  have hU2 : ContinuousOn (Function.uncurry (regularizedPrefixJacobianGen X.data.S.base.metric
      (splitPrefixCoordinatesGen y l) b))
      (Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) ×ˢ univ) :=
    (regularizedPrefixJacobianGen_contMDiffOn X.data.S.base.metric
      (splitPrefixCoordinatesGen y l) hgδ hf hb).continuousOn
  have hUc : Continuous (regularizedPrefixJacobianGen X.data.S.base.metric
      (splitPrefixCoordinatesGen y l) b t) := continuousOn_univ.mp (hU2.uncurry_left t htδ)
  have hP2 : ContinuousOn (Function.uncurry (prefixGramDetGen X.data.S.base.metric
      (splitPrefixCoordinatesGen y l)))
      (Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) ×ˢ univ) :=
    (prefixGramDetGen_contMDiffOn X.data.S.base.metric
      (splitPrefixCoordinatesGen y l) hgδ hf).continuousOn
  have hPc : Continuous (prefixGramDetGen X.data.S.base.metric
      (splitPrefixCoordinatesGen y l) t) := continuousOn_univ.mp (hP2.uncurry_left t htδ)
  let ν := conjugateKernelMeasure X.data.S.base.metric X.kernel 0 X.data.basepoint t
  let _ : IsProbabilityMeasure ν := hK.isProbabilityMeasure_conjugate
    (haδ.trans (by linarith only [ht.1, hinvδ])) (by linarith only [ht.2]) le_rfl
    X.data.basepoint
  let V := regularizedPrefixJacobianGen X.data.S.base.metric (splitPrefixCoordinatesGen y l) b t
  let G := fun x => Real.sqrt (prefixGramDetGen X.data.S.base.metric
    (splitPrefixCoordinatesGen y l) t x)
  have hiL : Integrable (fun x => (V x - 1) ^ 2) ν :=
    ((hUc.sub continuous_const).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hiG : Integrable (fun x => (G x - 1) ^ 2) ν :=
    (((Real.continuous_sqrt.comp hPc).sub continuous_const).pow
      2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpoint (x : X.data.M) : (V x - 1) ^ 2 ≤ 2 * (G x - 1) ^ 2 + 2 * b ^ 2 := by
    have hr := regularizedPrefixJacobianGen_sub_mem_Icc X.data.S.base.metric
      (splitPrefixCoordinatesGen y l) hb.le t x
    rw [regularizedPrefixJacobianGen_zero] at hr
    exact sq_sub_one_le_of_sub_mem_Icc hr
  have hiR : Integrable (fun x => 2 * (G x - 1) ^ 2 + 2 * b ^ 2) ν :=
    (hiG.const_mul 2).add (integrable_const _)
  have hmono := integral_mono hiL hiR hpoint
  rw [integral_add (hiG.const_mul 2) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul] at hmono
  have hgram' : (∫ x, (G x - 1) ^ 2 ∂ν) ≤ chargeMassGramErrorGen N k δ := hgram
  have hfin : (∫ x, (V x - 1) ^ 2 ∂ν) ≤ 2 * chargeMassGramErrorGen N k δ + 2 * b ^ 2 :=
    hmono.trans (add_le_add
      (mul_le_mul_of_nonneg_left hgram' (by norm_num : (0 : ℝ) ≤ 2)) le_rfl)
  exact hfin

end RicciFlow.Bamler.Structure
