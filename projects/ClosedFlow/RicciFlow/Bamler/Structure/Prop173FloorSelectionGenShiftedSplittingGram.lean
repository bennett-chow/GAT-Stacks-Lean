/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ShiftedStrongGramInheritance
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenStartupKernel

/-! # Shifted Gram inheritance at retained poles in every dimension

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Cl_splitting_macr_scale`. The
dimension-four inputs `integral_abs_le_common_reference_kernel_l2_of_scalar_floor_budget`
and `ClosedUnitRicciSource.shifted_gram_integral_le_original_error` with
`finrank ℝ E = 4` replaced by `0 < finrank ℝ E`. The proofs are those of dimension four;
only the dimensional constants change: the comparison constant is taken in dimension `n`,
the exponential potential moment is `exp ((n + 2) / 2)` (it is `exp 3` for `n = 4`), and
the entropy, center-distance and `Hn` constants are their dimension-`n` forms from
`Prop173FloorSelectionGenStartupKernel`.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open scoped Manifold ContDiff ENNReal NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

/-- The shifted-Gram transfer constant in dimension `n`, chosen before every source, pole
and coordinate rank. For `n = 4` it is `shiftedStrongGramTransferConstant` up to the
rewriting of the entropy and moment constants. -/
def shiftedStrongGramTransferConstantGen (n : ℕ) (A F γ : ℝ) : ℝ :=
  let M := 2 + γ⁻¹
  weightedKernelComparisonConstant n (1 / 4) 0 (-1)
    (A + (n : ℝ) / 2 * Real.log (M * (1 + 2 * (M - 1) / (n : ℝ))))
    (Real.toNNReal ((potentialSublevelCenterDistanceGen n A F + Real.sqrt (2 * Hn n)) /
      Real.sqrt γ)) (Real.toNNReal (2 / γ)) 0 * Real.sqrt (Real.exp (((n : ℝ) + 2) / 2))

/-- Positivity of the dimension-`n` shifted-Gram transfer constant. -/
theorem shiftedStrongGramTransferConstantGen_pos (n : ℕ) (A F γ : ℝ) :
    0 < shiftedStrongGramTransferConstantGen n A F γ :=
  mul_pos (weightedKernelComparisonConstant_pos _ _ _ _ _ _ _ _)
    (Real.sqrt_pos.2 (Real.exp_pos _))

section Transfer
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Dimension `n` form of `integral_abs_le_common_reference_kernel_l2_of_scalar_floor_budget`:
the scalar-floor age budget gives the two-pole L2 transfer with the dimension-`n` comparison
constant and the exponential moment `exp ((n + 2) / 2)`. -/
theorem integral_abs_le_common_reference_kernel_l2_of_scalar_floor_budget_gen
    (hn : 0 < Module.finrank ℝ E) (Y : ℝ) (D L0 L1 : ℝ≥0)
    (hsmall : 32 * (((1 - (1 / 4 : ℝ)) / (1 - 0)) /
      (1 - (1 - (1 / 4 : ℝ)) / (1 - 0))) *
        (kernelProfileLipschitz (Module.finrank ℝ E) 1 (-1) : ℝ) ^ 2 * L1 ≤ 1)
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {K : KernelFunction M} {a b s r t₀ t₁ κ : ℝ}
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (has : a ≤ s) (hsr : s < r) (ht₀ : r ≤ t₀) (ht₁ : r ≤ t₁)
    (ht₀b : t₀ ≤ b) (ht₁b : t₁ ≤ b) (hbudget : (t₀ - s) * κ ≤ 2) (p q : M)
    (hRnorm : ∀ x, -1 / (r - s) ≤ metricScalarAt (S.base.metric s) x)
    (hR : ∀ x, -κ ≤ metricScalarAt (S.base.metric s) x)
    (hN : -Y ≤ pointedNashEntropy S.base.metric K s t₀ p)
    (hL0 : t₀ - r ≤ L0 * (r - s)) (hL1 : t₁ - r ≤ L1 * (r - s))
    (hW : (riemannianWassersteinOne (S.base.metric r)
      (conjugateKernelProbability S.base.metric K hK (has.trans hsr.le) ht₀ ht₀b p)
      (conjugateKernelProbability S.base.metric K hK (has.trans hsr.le) ht₁ ht₁b q)).toReal
        ≤ D * Real.sqrt (r - s))
    (ψ : M → ℝ) (hψ : Continuous ψ) :
    (∫ x, |ψ x| ∂conjugateKernelMeasure S.base.metric K t₁ q s) ≤
      (weightedKernelComparisonConstant (Module.finrank ℝ E) (1 / 4) 0 (-1) Y D L0 L1 *
        Real.sqrt (Real.exp (((Module.finrank ℝ E : ℝ) + 2) / 2))) *
      Real.sqrt (∫ x, ψ x ^ 2 ∂conjugateKernelMeasure S.base.metric K t₀ p s) := by
  let g := S.base.metric
  let ν := conjugateKernelMeasure g K t₀ p s
  let μ := conjugateKernelMeasure g K t₁ q s
  let f := kernelPotential g K s t₀ p
  let w := fun x => Real.exp ((1 / 4 : ℝ) * f x)
  let C := weightedKernelComparisonConstant (Module.finrank ℝ E) (1 / 4) 0 (-1) Y D L0 L1
  have hst₀ : s < t₀ := hsr.trans_le ht₀
  have hst₁ : s < t₁ := hsr.trans_le ht₁
  let _ : NeZero (Module.finrank ℝ E) := ⟨hn.ne'⟩
  let _ : IsProbabilityMeasure ν := hK.isProbabilityMeasure_conjugate has hst₀.le ht₀b p
  have hC : 0 < C := weightedKernelComparisonConstant_pos _ _ _ _ _ _ _ _
  have hf : Continuous f := (kernelPotential_contMDiff hK has hst₀ ht₀b p).continuous
  have hw : Continuous w := Real.continuous_exp.comp (continuous_const.mul hf)
  have hw0 (x : M) : 0 ≤ w x := Real.exp_nonneg _
  have hcomp := weighted_kernel_measure_comparison_bound
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
    (-1) Y D L0 L1 hsmall
    S hS hK hg hflow hcarrier has hsr ht₀ ht₁ ht₀b ht₁b p q hRnorm hL0 hL1 hW (Or.inl hN)
  have hdom : μ ≤ ENNReal.ofReal C • ν.withDensity (fun x => ENNReal.ofReal (w x)) := by
    have hh := hcomp
    simp only [SolutionOn.family_metric, zero_mul, Real.exp_zero, ENNReal.ofReal_one,
      withDensity_const, one_smul] at hh
    convert! (postTransparency := .all) hh using 1
  let _ : IsFiniteMeasureOnCompacts ν := inferInstance
  have hiw : Integrable (fun x => |ψ x|) (ν.withDensity (fun x => ENNReal.ofReal (w x))) := by
    apply (integrable_withDensity_iff hw.measurable.ennreal_ofReal (by simp)).mpr
    have hi : Integrable (fun x => |ψ x| * w x) ν := by
      convert! (postTransparency := .all)
        (hψ.abs.mul hw).integrable_of_hasCompactSupport (μ := ν)
          (HasCompactSupport.of_compactSpace _) using 1
    simpa only [ENNReal.toReal_ofReal (hw0 _)] using hi
  have hmeasure := integral_mono_measure hdom
    (Eventually.of_forall (fun x => abs_nonneg (ψ x)))
    (hiw.smul_measure ENNReal.ofReal_ne_top)
  rw [integral_smul_measure, ENNReal.toReal_ofReal hC.le, smul_eq_mul,
    integral_withDensity_eq_integral_toReal_smul hw.measurable.ennreal_ofReal (by simp)] at hmeasure
  simp only [ENNReal.toReal_ofReal (hw0 _), smul_eq_mul] at hmeasure
  have he : Continuous (fun x => Real.exp ((1 / 2 : ℝ) * f x)) :=
    Real.continuous_exp.comp (continuous_const.mul hf)
  have hcs := integral_sqrt_mul_sqrt_le (μ := ν)
    ((hψ.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (he.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun x => sq_nonneg (ψ x)) (fun x => Real.exp_nonneg ((1 / 2 : ℝ) * f x))
  have hsqrt (x : M) : Real.sqrt (Real.exp ((1 / 2 : ℝ) * f x)) = w x := by
    apply (Real.sqrt_eq_iff_eq_sq (Real.exp_nonneg _) (Real.exp_nonneg _)).mpr
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  simp only [Pi.pow_apply, Real.sqrt_sq_eq_abs, hsqrt] at hcs
  have hexp := integral_exp_kernelPotential_le S hS ((Ioo_subset_Ioo le_rfl ht₀b).trans hflow)
    hg hK has hst₀ ht₀b p
    (by norm_num : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) (1 / 2)) hR
  have hexp3 : (∫ x, Real.exp ((1 / 2 : ℝ) * f x) ∂ν) ≤
      Real.exp (((Module.finrank ℝ E : ℝ) + 2) / 2) := by
    apply hexp.trans
    apply Real.exp_le_exp.mpr
    nlinarith only [hbudget]
  have hcs3 := hcs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hexp3)
    (Real.sqrt_nonneg (∫ x, ψ x ^ 2 ∂ν)))
  have hcomm : (∫ x, w x * |ψ x| ∂ν) = ∫ x, |ψ x| * w x ∂ν := by
    congr 1
    funext x
    exact mul_comm _ _
  rw [hcomm] at hmeasure
  change (∫ x, |ψ x| ∂μ) ≤ _
  calc
    _ ≤ C * (∫ x, |ψ x| * w x ∂ν) := hmeasure
    _ ≤ C * (Real.sqrt (∫ x, ψ x ^ 2 ∂ν) *
        Real.sqrt (Real.exp (((Module.finrank ℝ E : ℝ) + 2) / 2))) :=
      mul_le_mul_of_nonneg_left hcs3 hC.le
    _ = _ := by dsimp only [C]; ring

end Transfer

section Inheritance
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- Dimension `n` form of `shifted_gram_integral_le_original_error`: original splitting,
unit entropy/staticity and the potential cutoff give a uniform Gram L1 estimate at every time
of the shifted band, with the dimension-`n` transfer constant. -/
theorem ClosedUnitRicciSource.shifted_gram_integral_le_original_error_gen
    (hn : 0 < Module.finrank ℝ E) (A F : ℝ) {γ : ℝ}
    (hγ : γ ∈ Ioc (0 : ℝ) (1 / 10)) (X : ClosedUnitRicciSource.{u} E)
    (htime : X.time = 0) {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 512))
    (hsmall : δ ≤ ((3 + γ⁻¹)⁻¹) ^ 2 / 32)
    (hbudget : δ * (2 + γ⁻¹) ≤ 1)
    (ha : X.kernelStart ≤ splittingStart X.time δ 1)
    (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular)
    (hN : -A ≤ X.entropy) (hstatic : X.almostStatic δ)
    {k : ℕ} (y : Fin k → ℝ → X.data.M → ℝ)
    (hy : IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y)
    {t s : ℝ} (ht : t ∈ Icc (-2 : ℝ) (-1)) (q : X.data.M)
    (hq : Real.exp (-F / 4) / 2 ≤
      Real.exp (-kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint q / 4))
    (hs : s ∈ Icc (t - γ⁻¹) (t - γ)) (i j : Fin k) :
    (∫ x, |(X.data.S.base.metric s).inner x
      (gradientFun (X.data.S.base.metric s) (y i s) x)
      (gradientFun (X.data.S.base.metric s) (y j s) x) - (if i = j then 1 else 0)|
      ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t q s) ≤
    shiftedStrongGramTransferConstantGen (Module.finrank ℝ E) A F γ *
      Real.sqrt (Real.sqrt (9 * δ * (3 + γ⁻¹)) * (3 : ℝ) ^ (3 + γ⁻¹)) := by
  let S := X.data.S
  let g := S.base.metric
  let K := X.kernel
  let p := X.data.basepoint
  let a := X.kernelStart
  let M := 2 + γ⁻¹
  let ε := (3 + γ⁻¹)⁻¹
  let Y := A + (Module.finrank ℝ E : ℝ) / 2 *
    Real.log (M * (1 + 2 * (M - 1) / (Module.finrank ℝ E : ℝ)))
  let B := potentialSublevelCenterDistanceGen (Module.finrank ℝ E) A F +
    Real.sqrt (2 * Hn (Module.finrank ℝ E))
  let D : ℝ≥0 := Real.toNNReal (B / Real.sqrt γ)
  let L0 : ℝ≥0 := Real.toNNReal (2 / γ)
  have hK : IsEvolvingHeatKernel g a 0 K := by
    simpa only [g, S, K, a, htime] using X.isKernel
  have hJ' : Icc a 0 ⊆ X.domain.regular := by simpa only [a, htime] using hJ
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ'
  have hflow : Ioo a 0 ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hJ'
  have hcarrier : Icc a 0 ⊆ X.domain.carrier := hJ'.trans X.domain.regular_subset
  have hγinv : 0 < γ⁻¹ := inv_pos.mpr hγ.1
  have hM : 1 < M := by dsimp only [M]; linarith only [hγinv]
  have hε : ε ∈ Ioo (0 : ℝ) 1 := by
    have hb : 0 < 3 + γ⁻¹ := by linarith only [hγinv]
    exact ⟨inv_pos.mpr hb, (inv_lt_one₀ hb).2 (by linarith only [hγinv])⟩
  have hMinv : M ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    dsimp only [M]
    nlinarith only [hbudget]
  have haδ : a ≤ -δ⁻¹ := by
    simpa only [a, splittingStart, htime, one_pow, mul_one, zero_sub] using ha
  have haM : a ≤ -M := haδ.trans (neg_le_neg hMinv)
  have hsM : -M ≤ s := by dsimp only [M]; linarith only [hs.1, ht.1]
  have hs0 : s < 0 := by linarith only [hs.2, ht.2, hγ.1]
  have hst : s < t := by linarith only [hs.2, hγ.1]
  have ht0 : t ≤ 0 := by linarith only [ht.2]
  have has : a ≤ s := haM.trans hsM
  have hat : a ≤ t := has.trans hst.le
  have hδ8 : δ ∈ Ioc (0 : ℝ) (1 / 8) := ⟨hδ.1, by linarith only [hδ.2]⟩
  have hNM := X.entropy_lower_at_unit_past_age_gen hn A htime hδ8 ha hJ hN hstatic
    (show M ∈ Icc (1 : ℝ) δ⁻¹ from ⟨hM.le, hMinv⟩)
  have hNs : -Y ≤ pointedNashEntropy g K s 0 p :=
    pointedNashEntropy_ge_of_reference_le S X.data.isSolution hK hg le_rfl hflow
      hcarrier hn haM hsM hs0 p hNM
  have hsδ : s ∈ Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) := by
    simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub]
    constructor <;> linarith only [hsM, hMinv, hs.2, ht.2, hγ.1, hδ.2]
  have hR (x : X.data.M) : -δ ≤ metricScalarAt (g s) x := by
    have hh := hstatic.scalar_lower s (by simpa only [htime] using hsδ) x
    simpa only [one_pow, inv_one, mul_one] using hh
  have hδgap : δ * (t - s) ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left
      (show t - s ≤ M by dsimp only [M]; linarith only [hs.1]) hδ.1.le
    exact hh.trans hbudget
  have hRnorm (x : X.data.M) : -1 / (t - s) ≤ metricScalarAt (g s) x := by
    have hd : δ ≤ 1 / (t - s) :=
      (le_div_iff₀ (sub_pos.mpr hst)).2 hδgap
    have hneg : -1 / (t - s) ≤ -δ := by
      simpa only [neg_div] using neg_le_neg hd
    exact hneg.trans (hR x)
  have hmacroBudget : (0 - s) * δ ≤ 2 := by
    have hh := mul_le_mul_of_nonneg_right (show 0 - s ≤ M by linarith only [hsM]) hδ.1.le
    have hbudgetM : δ * M ≤ 1 := hbudget
    nlinarith only [hh, hbudgetM]
  have hB : 0 ≤ B := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hD : (D : ℝ) = B / Real.sqrt γ := Real.coe_toNNReal _ (div_nonneg hB (Real.sqrt_nonneg γ))
  have hL0 : (L0 : ℝ) = 2 / γ := Real.coe_toNNReal _ (div_nonneg (by norm_num) hγ.1.le)
  let μ := conjugateKernelProbability g K hK hat ht0 le_rfl p
  let ν := conjugateKernelProbability g K hK hat le_rfl ht0 q
  have hself : ν = (Measure.dirac q).toProbabilityMeasure := by
    apply Subtype.ext
    exact conjugateKernelMeasure_self g K t q
  have hmoment := X.integral_distance_le_at_potential_sublevel_gen hn A F htime hδ8
    ha hJ hN hstatic ht q hq
  have hW : (riemannianWassersteinOne (g t) μ ν).toReal ≤ D * Real.sqrt (t - s) := by
    rw [hself, riemannianWassersteinOne_comm,
      riemannianWassersteinOne_dirac_toReal_eq_integral]
    apply hmoment.trans
    rw [hD]
    have hh := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (show γ ≤ t - s by linarith only [hs.2])) (div_nonneg hB (Real.sqrt_nonneg γ))
    rw [div_mul_cancel₀ _ (ne_of_gt (Real.sqrt_pos.2 hγ.1))] at hh
    exact hh
  have hwait : 0 - t ≤ L0 * (t - s) := by
    rw [hL0, div_mul_eq_mul_div, le_div_iff₀ hγ.1]
    have h1 := mul_le_mul_of_nonneg_right (show 0 - t ≤ 2 by linarith only [ht.1]) hγ.1.le
    have h2 := mul_le_mul_of_nonneg_left (show γ ≤ t - s by linarith only [hs.2])
      (by norm_num : (0 : ℝ) ≤ 2)
    linarith only [h1, h2]
  let ψ := fun x => (g s).inner x (gradientFun (g s) (y i s) x)
    (gradientFun (g s) (y j s) x) - (if i = j then 1 else 0)
  have hband : Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) ⊆ Icc a 0 := by
    intro v hv
    simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub] at hv
    exact ⟨haδ.trans hv.1, hv.2.trans (neg_nonpos.mpr hδ.1.le)⟩
  have hmetric := hg.contMDiffOn.mono (prod_mono hband Subset.rfl)
  let Φ := fun v x => (g v).inner x (gradientFun (g v) (y i v) x)
    (gradientFun (g v) (y j v) x) - (if i = j then 1 else 0)
  have hΦ : ContinuousOn (Function.uncurry Φ)
      (Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) ×ˢ univ) :=
    (gradient_pairing_continuousOn_family g hmetric (y i) (y j)
      (hy.smooth i) (hy.smooth j)).sub continuousOn_const
  have hψ : Continuous ψ := continuousOn_univ.mp (hΦ.uncurry_left s hsδ)
  have hcomp := integral_abs_le_common_reference_kernel_l2_of_scalar_floor_budget_gen
    hn Y D L0 0 (by simp) S X.data.isSolution hK hg hflow hcarrier has hst ht0
    le_rfl le_rfl ht0 hmacroBudget p q hRnorm hR hNs hwait (by simp) hW ψ hψ
  have hsε : s ∈ Icc (splittingStart 0 ε 1) (splittingEnd 0 ε 1) := by
    simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub, ε, inv_inv]
    dsimp only [M] at hsM
    constructor <;> linarith only [hsM, hs.2, ht.2, hγ.1, hε.2]
  have hGram := hy.gram_rpow_integral_le_on_epsilon_band X.data.isSolution hK hg
    (by simpa only [a, splittingStart, htime, one_pow, mul_one, zero_sub] using ha)
    le_rfl (by simpa only [splittingStart, one_pow, mul_one, zero_sub] using
      (Ioo_subset_Ioo haδ le_rfl).trans hflow) (hband.trans hcarrier)
    hδ.1 hε hsmall (by norm_num : (0 : ℝ) < 1) hsε
    (show (2 : ℝ) ∈ Icc (1 : ℝ) ε⁻¹ by
      simp only [ε, inv_inv]; constructor <;> linarith only [hγinv]) i j
  have hGram' : (∫ x, ψ x ^ 2 ∂conjugateKernelMeasure g K 0 p s) ≤
      Real.sqrt (9 * δ * (3 + γ⁻¹)) * (3 : ℝ) ^ (3 + γ⁻¹) := by
    simpa only [Real.rpow_two, sq_abs, ε, inv_inv, div_inv_eq_mul] using hGram
  exact hcomp.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hGram')
    (shiftedStrongGramTransferConstantGen_pos _ A F γ).le)
end Inheritance

end RicciFlow.Bamler.Structure
