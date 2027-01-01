/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenChargeMassEnergy
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenStoppingTest
import RicciFlow.Bamler.Entropy.CutoffHeatChargeIdentity
import RicciFlow.Analysis.Heat.Evolving.ProductEnergy

/-! # Row estimates for the `k`-coordinate charge

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_R_omega_n2_omega`
(line 6575). On an original row in dimension `n`, with `w = e^{αf}` and the time cutoff `χ`:

* `ClosedUnitRicciSource.chargeMass_cauchySchwarz`: `∫∫ |u v| ≤ (∫∫ u²)^{1/2} (∫∫ v²)^{1/2}`
  on `[-4, -1/2]`;
* `ClosedUnitRicciSource.chargeMass_weight_energies`: `∫∫ (B w)²`, `∫∫ (R w)²` and `∫∫ w²` are
  at most `Cw(n, A)`, where `B = splitChargeAdjointCoefficientGen` is the coefficient of the
  exponential-weight adjoint identity (`integral_cutoff_heat_charge_eq_source_add_adjoint_pairing`);
* `ClosedUnitRicciSource.chargeMass_prefix_term_le`: for every prefix `l` and `b > 0`,
  `∫∫ χ (8 W_l - □ u_{l,b}) w ≤ 8 H + (7/2 P)^{1/2} Cw^{1/2}`: the identity turns the left side
  into `8 ∫∫ χ W_l w + ∫∫ (u_{l,b} - 1) B w`;
* `ClosedUnitRicciSource.chargeMass_scalar_term_le`: `∫∫ χ |R| u_{k,b} w ≤ (n δ)^{1/2} Cw^{1/2} +
  (7/2 P)^{1/2} Cw^{1/2}`, from `u ≤ 1 + |u - 1|`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open RicciFlow.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open RicciFlow.Geometry.Metric.Family DifferentialGeometry.Analysis.Parabolic.Energy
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

/-- The coefficient of the exponential-weight adjoint identity in dimension `n`, for the
macroscopic cutoff and the conjugate kernel of the basepoint at time `0`. -/
def splitChargeAdjointCoefficientGen (X : ClosedUnitRicciSource.{u} E) (α t : ℝ)
    (x : X.data.M) : ℝ :=
  deriv macroJacobianTimeCutoff t + macroJacobianTimeCutoff t *
    (α * ((Module.finrank ℝ E : ℝ) / (2 * (0 - t)) - metricScalarAt (X.data.S.base.metric t) x) +
      (α ^ 2 - α) * normGradSqFun (X.data.S.base.metric t)
        (kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint) x)

/-- The common weighted-energy constant: pointwise constant times improved-energy budget. -/
def chargeMassWeightConstantGen (d : ℕ) (A : ℝ) : ℝ :=
  chargeMassCoefficientConstantGen d (3 * timeCutoffDerivConstant) *
    chargeMassEnergyConstantGen d A

/-! ## Cauchy–Schwarz on the band -/

/-- **Cauchy–Schwarz on `[-4, -1/2]`.** -/
theorem ClosedUnitRicciSource.chargeMass_cauchySchwarz (X : ClosedUnitRicciSource.{u} E)
    (htime : X.time = 0) (ha4 : X.kernelStart ≤ -4)
    (hJ : Icc X.kernelStart 0 ⊆ X.domain.regular) (u v : ℝ → X.data.M → ℝ)
    (hu : ContinuousOn (Function.uncurry u) (Icc (-4 : ℝ) (-1 / 2) ×ˢ univ))
    (hv : ContinuousOn (Function.uncurry v) (Icc (-4 : ℝ) (-1 / 2) ×ˢ univ)) {Cu Cv : ℝ}
    (hu2 : (∫ t in (-4 : ℝ)..(-1 / 2), ∫ x, u t x ^ 2
      ∂conjugateKernelMeasure X.data.S.base.metric X.kernel 0 X.data.basepoint t) ≤ Cu)
    (hv2 : (∫ t in (-4 : ℝ)..(-1 / 2), ∫ x, v t x ^ 2
      ∂conjugateKernelMeasure X.data.S.base.metric X.kernel 0 X.data.basepoint t) ≤ Cv) :
    IntervalIntegrable (fun t => ∫ x, |u t x * v t x|
        ∂conjugateKernelMeasure X.data.S.base.metric X.kernel 0 X.data.basepoint t)
        volume (-4) (-1 / 2) ∧
      (∫ t in (-4 : ℝ)..(-1 / 2), ∫ x, |u t x * v t x|
        ∂conjugateKernelMeasure X.data.S.base.metric X.kernel 0 X.data.basepoint t) ≤
        Real.sqrt Cu * Real.sqrt Cv := by
  have hK : IsEvolvingHeatKernel X.data.S.base.metric X.kernelStart 0 X.kernel := by
    simpa only [htime] using X.isKernel
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hcs := abs_product_time_integrable_and_le_sqrt_energies hK hg ha4
    (by norm_num : (-4 : ℝ) ≤ -1 / 2) (by norm_num : (-1 / 2 : ℝ) < 0) le_rfl
    X.data.basepoint u v hu hv
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr hcs.1,
    hcs.2.trans ?_⟩
  exact mul_le_mul (Real.sqrt_le_sqrt hu2) (Real.sqrt_le_sqrt hv2) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)

/-! ## Continuity on the band -/

/-- The adjoint coefficient is continuous on the band. -/
theorem ClosedUnitRicciSource.splitChargeAdjointCoefficientGen_continuousOn
    (X : ClosedUnitRicciSource.{u} E) (htime : X.time = 0) (ha4 : X.kernelStart ≤ -4)
    (hJ : Icc X.kernelStart 0 ⊆ X.domain.regular) (α : ℝ) :
    ContinuousOn (Function.uncurry (splitChargeAdjointCoefficientGen X α))
      (Icc (-4 : ℝ) (-1 / 2) ×ˢ univ) := by
  let g := X.data.S.base.metric
  let D := Icc (-4 : ℝ) (-1 / 2)
  let f := fun t => kernelPotential g X.kernel t 0 X.data.basepoint
  have hK : IsEvolvingHeatKernel g X.kernelStart 0 X.kernel := by
    simpa only [htime] using X.isKernel
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hDtime : D ⊆ Icc X.kernelStart 0 := fun t ht =>
    ⟨by linarith only [ha4, ht.1], by linarith only [ht.2]⟩
  have hbefore : D ⊆ Ico X.kernelStart 0 := fun t ht =>
    ⟨(hDtime ht).1, by linarith only [ht.2]⟩
  have hmetric := hg.contMDiffOn.mono (prod_mono hDtime Subset.rfl)
  have hf := (kernelPotential_contMDiffOn_earlier hK le_rfl X.data.basepoint).mono
    (prod_mono hbefore Subset.rfl)
  have hq : ContinuousOn (fun z : ℝ × X.data.M =>
      normGradSqFun (g z.1) (f z.1) z.2) (D ×ˢ univ) := by
    simpa only [normGradSqFun, gradient_eq_gradFun] using
      (contMDiffOn_gradient_energy_of_joint_metric_within_normed
        g (u := f) hmetric hf).continuousOn
  have hR : ContinuousOn (fun z : ℝ × X.data.M => metricScalarAt (g z.1) z.2) (D ×ˢ univ) :=
    (contMDiffOn_scalar_of_joint_metric_normed g hmetric).continuousOn
  have hτne : ∀ z ∈ D ×ˢ (univ : Set X.data.M), 2 * (0 - z.1) ≠ 0 := by
    intro z hz
    have hh := hz.1.2
    linarith only [hh]
  have hfrac : ContinuousOn (fun z : ℝ × X.data.M =>
      (Module.finrank ℝ E : ℝ) / (2 * (0 - z.1))) (D ×ˢ univ) :=
    continuousOn_const.div (continuousOn_const.mul (continuousOn_const.sub
      continuous_fst.continuousOn)) hτne
  have hχ := macroJacobianTimeCutoff_contDiff
  have hχc : ContinuousOn (fun z : ℝ × X.data.M => macroJacobianTimeCutoff z.1) (D ×ˢ univ) :=
    (hχ.continuous.comp continuous_fst).continuousOn
  have hχdc : ContinuousOn (fun z : ℝ × X.data.M => deriv macroJacobianTimeCutoff z.1)
      (D ×ˢ univ) := ((hχ.continuous_deriv (by simp)).comp continuous_fst).continuousOn
  exact (hχdc.add (hχc.mul ((continuousOn_const.mul (hfrac.sub hR)).add
    (continuousOn_const.mul hq)))).congr (fun _ _ => rfl)

/-! ## Weighted energies -/

/-- **The three weighted energies** `∫∫ (B w)²`, `∫∫ (R w)²`, `∫∫ w²` are at most `Cw(n, A)`. -/
theorem ClosedUnitRicciSource.chargeMass_weight_energies
    (hn : 0 < Module.finrank ℝ E) (A : ℝ) (X : ClosedUnitRicciSource.{u} E)
    (htime : X.time = 0) {δ α : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 8))
    (ha : X.kernelStart ≤ splittingStart 0 δ 1) (hJ : Icc X.kernelStart 0 ⊆ X.domain.regular)
    (hN : -A ≤ X.entropy) (hstatic : X.almostStatic δ)
    (hα : α ∈ Icc (0 : ℝ) (1 / (5120 * ((Module.finrank ℝ E : ℝ) + 2)))) :
    (∫ t in (-4 : ℝ)..(-1 / 2), ∫ x, (splitChargeAdjointCoefficientGen X α t x *
        Real.exp (α * kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint x)) ^ 2
        ∂conjugateKernelMeasure X.data.S.base.metric X.kernel 0 X.data.basepoint t) ≤
      chargeMassWeightConstantGen (Module.finrank ℝ E) A ∧
    (∫ t in (-4 : ℝ)..(-1 / 2), ∫ x, (metricScalarAt (X.data.S.base.metric t) x *
        Real.exp (α * kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint x)) ^ 2
        ∂conjugateKernelMeasure X.data.S.base.metric X.kernel 0 X.data.basepoint t) ≤
      chargeMassWeightConstantGen (Module.finrank ℝ E) A ∧
    (∫ t in (-4 : ℝ)..(-1 / 2), ∫ x,
        Real.exp (α * kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint x) ^ 2
        ∂conjugateKernelMeasure X.data.S.base.metric X.kernel 0 X.data.basepoint t) ≤
      chargeMassWeightConstantGen (Module.finrank ℝ E) A := by
  let g := X.data.S.base.metric
  let K := X.kernel
  let a := X.kernelStart
  let D := Icc (-4 : ℝ) (-1 / 2)
  let f := fun t => kernelPotential g K t 0 X.data.basepoint
  let Cc := chargeMassCoefficientConstantGen (Module.finrank ℝ E) (3 * timeCutoffDerivConstant)
  have hK : IsEvolvingHeatKernel g a 0 K := by simpa only [htime] using X.isKernel
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hinv : 8 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ.2]
  have ha8 : a ≤ -8 := by
    have hh := ha
    simp only [splittingStart, one_pow, mul_one, zero_sub] at hh
    linarith only [hh, hinv]
  have hDtime : D ⊆ Icc a 0 := fun t ht =>
    ⟨by linarith only [ha8, ht.1], by linarith only [ht.2]⟩
  have hbefore : D ⊆ Ico a 0 := fun t ht => ⟨(hDtime ht).1, by linarith only [ht.2]⟩
  have hmetric := hg.contMDiffOn.mono (prod_mono hDtime Subset.rfl)
  have hf := (kernelPotential_contMDiffOn_earlier hK le_rfl X.data.basepoint).mono
    (prod_mono hbefore Subset.rfl)
  have hR : ContinuousOn (fun z : ℝ × X.data.M => metricScalarAt (g z.1) z.2) (D ×ˢ univ) :=
    (contMDiffOn_scalar_of_joint_metric_normed g hmetric).continuousOn
  have hBc := X.splitChargeAdjointCoefficientGen_continuousOn htime
    (by linarith only [ha8]) hJ α
  have hwc : ContinuousOn (fun z : ℝ × X.data.M => Real.exp (α * f z.1 z.2)) (D ×ˢ univ) :=
    Real.continuous_exp.comp_continuousOn (hf.continuousOn.const_mul α)
  have hδ' : δ ∈ Ioc (0 : ℝ) (1 / 8) := hδ
  have ha' : X.kernelStart ≤ splittingStart X.time δ 1 := by rw [htime]; exact ha
  have hJ' : Icc X.kernelStart X.time ⊆ X.domain.regular := by rw [htime]; exact hJ
  have hCc : 0 ≤ Cc := by
    dsimp only [Cc, chargeMassCoefficientConstantGen]
    positivity
  have hE := X.chargeMass_weighted_energy_le_gen hn A htime hδ' ha' hJ' hN hstatic hα Cc hCc
  have hexp2 (t : ℝ) (x : X.data.M) :
      Real.exp (α * f t x) ^ 2 = Real.exp (2 * α * f t x) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hα1 : α ∈ Icc (0 : ℝ) 1 := ⟨hα.1, hα.2.trans (by
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _
    nlinarith only [this])⟩
  have hτ (t : ℝ) (ht : t ∈ D) : -t ∈ Icc (1 / 2 : ℝ) 4 := ⟨by linarith only [ht.2],
    by linarith only [ht.1]⟩
  have hn0 : (0 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _
  refine ⟨?_, ?_, ?_⟩
  · refine (hE (fun t x => (splitChargeAdjointCoefficientGen X α t x *
      Real.exp (α * f t x)) ^ 2) (((hBc.mul hwc).pow 2).congr fun _ _ => rfl) ?_).2
    intro t ht x
    have hB := chargeMass_adjoint_coefficient_sq_le_gen (τ := -t) (R := metricScalarAt (g t) x)
      (Q := normGradSqFun (g t) (f t) x) hn0 (hτ t ht) (normSq0S_nonneg _ _ _ _)
      (scalar_sq_le_dim_mul_normSq_ricci (g t) x) hα1 (macroJacobianTimeCutoff_mem_Icc t)
      (abs_deriv_macroJacobianTimeCutoff_le t)
    change (splitChargeAdjointCoefficientGen X α t x * Real.exp (α * f t x)) ^ 2 ≤ _
    rw [mul_pow, hexp2]
    unfold splitChargeAdjointCoefficientGen
    rw [zero_sub]
    exact mul_le_mul_of_nonneg_right hB (Real.exp_nonneg _)
  · refine (hE (fun t x => (metricScalarAt (g t) x * Real.exp (α * f t x)) ^ 2)
      (((hR.mul hwc).pow 2).congr fun _ _ => rfl) ?_).2
    intro t ht x
    have hB := (chargeMass_scalar_sq_le_gen (M := 3 * timeCutoffDerivConstant)
      (Q := normGradSqFun (g t) (f t) x) hn0 (hτ t ht) (normSq0S_nonneg _ _ _ _)
      (scalar_sq_le_dim_mul_normSq_ricci (g t) x)).1
    change (metricScalarAt (g t) x * Real.exp (α * f t x)) ^ 2 ≤ _
    rw [mul_pow, hexp2]
    exact mul_le_mul_of_nonneg_right hB (Real.exp_nonneg _)
  · refine (hE (fun t x => Real.exp (α * f t x) ^ 2) ((hwc.pow 2).congr fun _ _ => rfl) ?_).2
    intro t ht x
    have hB := (chargeMass_scalar_sq_le_gen (M := 3 * timeCutoffDerivConstant)
      (Q := normGradSqFun (g t) (f t) x) hn0 (hτ t ht) (normSq0S_nonneg _ _ _ _)
      (scalar_sq_le_dim_mul_normSq_ricci (g t) x)).2
    change Real.exp (α * f t x) ^ 2 ≤ _
    rw [hexp2]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hB (Real.exp_nonneg (2 * α * f t x))

/-! ## The prefix terms -/

/-- The Hessian majorant `W_l` is continuous on the band. -/
theorem ClosedUnitRicciSource.splitHessianSummandGen_continuousOn_chargeMass
    (X : ClosedUnitRicciSource.{u} E) {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 8))
    (ha : X.kernelStart ≤ splittingStart 0 δ 1) (hJ : Icc X.kernelStart 0 ⊆ X.domain.regular)
    {k : ℕ} (y : Fin k → ℝ → X.data.M → ℝ)
    (hy : IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y)
    (l : Fin (k + 1)) :
    ContinuousOn (Function.uncurry (splitHessianSummandGen X y l))
      (Icc (-4 : ℝ) (-1 / 2) ×ˢ univ) := by
  classical
  let g := X.data.S.base.metric
  let D := Icc (-4 : ℝ) (-1 / 2)
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hinv : 8 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ.2]
  have haδ : X.kernelStart ≤ -δ⁻¹ := by
    simpa only [splittingStart, one_pow, mul_one, zero_sub] using ha
  have hDtime : D ⊆ Icc X.kernelStart 0 := fun t ht =>
    ⟨by linarith only [haδ, hinv, ht.1], by linarith only [ht.2]⟩
  have hsub : D ⊆ Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) := by
    intro t ht
    simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub]
    constructor <;> linarith only [ht.1, ht.2, hinv, hδ.2]
  have hmetric := hg.contMDiffOn.mono (prod_mono hDtime Subset.rfl)
  have hys (i : Fin k) := (hy.smooth i).mono (prod_mono hsub Subset.rfl)
  have hhess (i : Fin k) : ContinuousOn (fun z : ℝ × X.data.M =>
      normSq0S (g z.1) z.2 2 (hessTensorAt (g z.1) (y i z.1) z.2)) (D ×ˢ univ) :=
    hessTensorAt_normSq_family_continuousOn g (uniqueDiffOn_Icc (by norm_num))
      hmetric (X.data.isSolution.smoothMetric.metricTensor_cont.mono
        (hDtime.trans (hJ.trans X.domain.regular_subset))) (y i) (hys i)
  have hgrad (i : Fin k) : ContinuousOn (fun z : ℝ × X.data.M =>
      Real.sqrt (normGradSqFun (g z.1) (y i z.1) z.2)) (D ×ˢ univ) :=
    (contMDiffOn_gradient_energy_of_joint_metric_within_normed g hmetric
      (hys i)).continuousOn.sqrt
  change ContinuousOn (fun z : ℝ × X.data.M => if 2 ≤ l.val then
    (∑ i : Fin k, if i.val < l.val then
      normSq0S (g z.1) z.2 2 (hessTensorAt (g z.1) (y i z.1) z.2) else 0) *
    (∑ i : Fin k, if i.val < l.val then
      Real.sqrt (normGradSqFun (g z.1) (y i z.1) z.2) ^ (l.val - 2) else 0)
    else 0) (D ×ˢ univ)
  refine continuousOn_ite_zero _ fun _ => ContinuousOn.mul ?_ ?_
  · refine continuousOn_finsetSum _ fun i _ => continuousOn_ite_zero _ fun _ => ?_
    exact hhess i
  · refine continuousOn_finsetSum _ fun i _ => continuousOn_ite_zero _ fun _ => ?_
    exact (hgrad i).pow _

/-- **One prefix term.** If `∫∫ χ W_l w ≤ H` and `∫ (u_{l,b} - 1)² dν_t ≤ P` on the band, then
`∫∫ χ (8 W_l - □ u_{l,b}) w ≤ 8 H + (7/2 P)^{1/2} Cw^{1/2}`. -/
theorem ClosedUnitRicciSource.chargeMass_prefix_term_le
    (hn : 0 < Module.finrank ℝ E) (A : ℝ) (X : ClosedUnitRicciSource.{u} E)
    (htime : X.time = 0) {δ α β : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 8))
    (ha : X.kernelStart ≤ splittingStart 0 δ 1) (hJ : Icc X.kernelStart 0 ⊆ X.domain.regular)
    (hN : -A ≤ X.entropy) (hstatic : X.almostStatic δ)
    (hα : α ∈ Icc (0 : ℝ) (1 / (5120 * ((Module.finrank ℝ E : ℝ) + 2))))
    {k : ℕ} (y : Fin k → ℝ → X.data.M → ℝ)
    (hy : IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y)
    (hβ : 0 < β) (l : Fin (k + 1)) {H P : ℝ}
    (hH : (∫ t in (-4 : ℝ)..(-1 / 2), ∫ x, macroJacobianTimeCutoff t *
        splitHessianSummandGen X y l t x *
        Real.exp (α * kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint x)
        ∂conjugateKernelMeasure X.data.S.base.metric X.kernel 0 X.data.basepoint t) ≤ H)
    (hP : ∀ t ∈ Icc (-4 : ℝ) (-1 / 2),
      (∫ x, (splitPrefixRegularizedJacobianGen X y l β t x - 1) ^ 2
        ∂conjugateKernelMeasure X.data.S.base.metric X.kernel 0 X.data.basepoint t) ≤ P) :
    IntervalIntegrable (fun t => ∫ x, macroJacobianTimeCutoff t *
        (8 * splitHessianSummandGen X y l t x -
          (derivWithin (fun r => splitPrefixRegularizedJacobianGen X y l β r x)
            (Icc (-4 : ℝ) (-1 / 2)) t -
          sliceLaplacian X.data.S.base.metric t (splitPrefixRegularizedJacobianGen X y l β t) x)) *
        Real.exp (α * kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint x)
        ∂conjugateKernelMeasure X.data.S.base.metric X.kernel 0 X.data.basepoint t)
      volume (-4) (-1 / 2) ∧
    (∫ t in (-4 : ℝ)..(-1 / 2), ∫ x, macroJacobianTimeCutoff t *
        (8 * splitHessianSummandGen X y l t x -
          (derivWithin (fun r => splitPrefixRegularizedJacobianGen X y l β r x)
            (Icc (-4 : ℝ) (-1 / 2)) t -
          sliceLaplacian X.data.S.base.metric t (splitPrefixRegularizedJacobianGen X y l β t) x)) *
        Real.exp (α * kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint x)
        ∂conjugateKernelMeasure X.data.S.base.metric X.kernel 0 X.data.basepoint t) ≤
      8 * H + Real.sqrt (7 / 2 * P) *
        Real.sqrt (chargeMassWeightConstantGen (Module.finrank ℝ E) A) := by
  let g := X.data.S.base.metric
  let K := X.kernel
  let a := X.kernelStart
  let p := X.data.basepoint
  let D := Icc (-4 : ℝ) (-1 / 2)
  let ν := fun t => conjugateKernelMeasure g K 0 p t
  let U := splitPrefixRegularizedJacobianGen X y l β
  let B := splitChargeAdjointCoefficientGen X α
  let w := fun t x => Real.exp (α * kernelPotential g K t 0 p x)
  have hK : IsEvolvingHeatKernel g a 0 K := by simpa only [htime] using X.isKernel
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hinv : 8 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ.2]
  have haδ : a ≤ -δ⁻¹ := by
    simpa only [splittingStart, one_pow, mul_one, zero_sub] using ha
  have ha8 : a ≤ -8 := by linarith only [haδ, hinv]
  have hDtime : D ⊆ Icc a 0 := fun t ht =>
    ⟨by linarith only [ha8, ht.1], by linarith only [ht.2]⟩
  have hbefore : D ⊆ Ico a 0 := fun t ht => ⟨(hDtime ht).1, by linarith only [ht.2]⟩
  have hsub : D ⊆ Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) := by
    intro t ht
    simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub]
    constructor <;> linarith only [ht.1, ht.2, hinv, hδ.2]
  have hgD : LocallySmoothOn g D := (show LocallySmoothOn g (Icc a 0) from hg).mono hDtime
  have hf : ∀ i, ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (Function.uncurry (splitPrefixCoordinatesGen y l i)) (D ×ˢ (univ : Set X.data.M)) :=
    fun i => (hy.smooth _).mono (prod_mono hsub Subset.rfl)
  have hU : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (Function.uncurry U) (D ×ˢ univ) :=
    regularizedPrefixJacobianGen_contMDiffOn g (splitPrefixCoordinatesGen y l) hgD hf hβ
  have hW := X.splitHessianSummandGen_continuousOn_chargeMass hδ ha hJ y hy l
  have hchi0 : macroJacobianTimeCutoff (-4) = 0 :=
    macroJacobianTimeCutoff_eq_zero_of_outside (Or.inl le_rfl)
  have hchi1 : macroJacobianTimeCutoff (-1 / 2) = 0 :=
    macroJacobianTimeCutoff_eq_zero_of_outside (Or.inr le_rfl)
  have hftc := integral_cutoff_heat_charge_eq_source_add_adjoint_pairing X.data.S
    X.data.isSolution (Ioo_subset_Icc_self.trans hJ) hg hK (by linarith only [ha8] : a ≤ -4)
    (by norm_num : (-4 : ℝ) < -1 / 2) (by norm_num : (-1 / 2 : ℝ) < 0) le_rfl p α 8 U
    (splitHessianSummandGen X y l) hU hW macroJacobianTimeCutoff
    macroJacobianTimeCutoff_contDiff hchi0 hchi1
  have heq : (∫ t in (-4 : ℝ)..(-1 / 2), ∫ x, macroJacobianTimeCutoff t *
        (8 * splitHessianSummandGen X y l t x -
          (derivWithin (fun r => U r x) (Icc (-4 : ℝ) (-1 / 2)) t -
          sliceLaplacian g t (U t) x)) * w t x ∂ν t) =
      8 * (∫ t in (-4 : ℝ)..(-1 / 2), ∫ x, macroJacobianTimeCutoff t *
        splitHessianSummandGen X y l t x * w t x ∂ν t) +
      ∫ t in (-4 : ℝ)..(-1 / 2), ∫ x, (U t x - 1) * B t x * w t x ∂ν t := hftc.2
  -- the adjoint pairing
  have hUc : ContinuousOn (Function.uncurry fun t x => U t x - 1) (D ×ˢ univ) :=
    (hU.continuousOn.sub continuousOn_const).congr fun _ _ => rfl
  have hBc : ContinuousOn (Function.uncurry B) (D ×ˢ univ) :=
    X.splitChargeAdjointCoefficientGen_continuousOn htime (by linarith only [ha8]) hJ α
  have hf0 := (kernelPotential_contMDiffOn_earlier hK le_rfl p).mono
    (prod_mono hbefore Subset.rfl)
  have hwc : ContinuousOn (Function.uncurry w) (D ×ˢ univ) :=
    Real.continuous_exp.comp_continuousOn (hf0.continuousOn.const_mul α)
  have hVc : ContinuousOn (Function.uncurry fun t x => B t x * w t x) (D ×ˢ univ) :=
    (hBc.mul hwc).congr fun _ _ => rfl
  have hUmean : ContinuousOn (fun t => ∫ x, (U t x - 1) ^ 2 ∂ν t) D :=
    hK.continuousOn_conjugate_moving_integral hg (by linarith only [ha8] : a < 0) le_rfl p
      hDtime _ ((hUc.pow 2).congr fun _ _ => rfl)
  have hu2 : (∫ t in (-4 : ℝ)..(-1 / 2), ∫ x, (U t x - 1) ^ 2 ∂ν t) ≤ 7 / 2 * P := by
    have hh := intervalIntegral.integral_mono_on (μ := volume)
      (by norm_num : (-4 : ℝ) ≤ -1 / 2)
      (hUmean.intervalIntegrable_of_Icc (by norm_num)) intervalIntegrable_const hP
    rw [intervalIntegral.integral_const] at hh
    simpa only [smul_eq_mul, show (-1 / 2 : ℝ) - -4 = 7 / 2 by norm_num] using hh
  have hv2 := (X.chargeMass_weight_energies hn A htime hδ ha hJ hN hstatic hα).1
  have hcs := X.chargeMass_cauchySchwarz htime (by linarith only [ha8]) hJ
    (fun t x => U t x - 1) (fun t x => B t x * w t x) hUc hVc hu2 hv2
  have hPmean : ContinuousOn (fun t => ∫ x, (U t x - 1) * B t x * w t x ∂ν t) D :=
    hK.continuousOn_conjugate_moving_integral hg (by linarith only [ha8] : a < 0) le_rfl p
      hDtime _ (((hUc.mul hBc).mul hwc).congr fun _ _ => rfl)
  have hsigned : (∫ t in (-4 : ℝ)..(-1 / 2), ∫ x, (U t x - 1) * B t x * w t x ∂ν t) ≤
      ∫ t in (-4 : ℝ)..(-1 / 2), ∫ x, |(U t x - 1) * (B t x * w t x)| ∂ν t := by
    refine intervalIntegral.integral_mono_on (by norm_num)
      (hPmean.intervalIntegrable_of_Icc (by norm_num)) hcs.1 fun t _ => ?_
    calc (∫ x, (U t x - 1) * B t x * w t x ∂ν t)
        ≤ |∫ x, (U t x - 1) * B t x * w t x ∂ν t| := le_abs_self _
      _ ≤ ∫ x, |(U t x - 1) * B t x * w t x| ∂ν t := abs_integral_le_integral_abs
      _ = ∫ x, |(U t x - 1) * (B t x * w t x)| ∂ν t := by simp only [mul_assoc]
  refine ⟨hftc.1, ?_⟩
  calc _ = _ := heq
    _ ≤ 8 * H + Real.sqrt (7 / 2 * P) *
        Real.sqrt (chargeMassWeightConstantGen (Module.finrank ℝ E) A) :=
      add_le_add (mul_le_mul_of_nonneg_left hH (by norm_num)) (hsigned.trans hcs.2)

/-! ## The scalar term -/

/-- **The scalar term.** If `∫ (u_{k,b} - 1)² dν_t ≤ P` on the band, then
`∫∫ χ |R| u_{k,b} w ≤ (n δ)^{1/2} Cw^{1/2} + (7/2 P)^{1/2} Cw^{1/2}`. -/
theorem ClosedUnitRicciSource.chargeMass_scalar_term_le
    (hn : 0 < Module.finrank ℝ E) (A : ℝ) (X : ClosedUnitRicciSource.{u} E)
    (htime : X.time = 0) {δ α β : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 8))
    (ha : X.kernelStart ≤ splittingStart 0 δ 1) (hJ : Icc X.kernelStart 0 ⊆ X.domain.regular)
    (hN : -A ≤ X.entropy) (hstatic : X.almostStatic δ)
    (hα : α ∈ Icc (0 : ℝ) (1 / (5120 * ((Module.finrank ℝ E : ℝ) + 2))))
    {k : ℕ} (y : Fin k → ℝ → X.data.M → ℝ)
    (hy : IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y)
    (hβ : 0 < β) {P : ℝ}
    (hP : ∀ t ∈ Icc (-4 : ℝ) (-1 / 2),
      (∫ x, (splitPrefixRegularizedJacobianGen X y (Fin.last k) β t x - 1) ^ 2
        ∂conjugateKernelMeasure X.data.S.base.metric X.kernel 0 X.data.basepoint t) ≤ P) :
    IntervalIntegrable (fun t => ∫ x, macroJacobianTimeCutoff t *
        (|metricScalarAt (X.data.S.base.metric t) x| *
          splitPrefixRegularizedJacobianGen X y (Fin.last k) β t x) *
        Real.exp (α * kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint x)
        ∂conjugateKernelMeasure X.data.S.base.metric X.kernel 0 X.data.basepoint t)
      volume (-4) (-1 / 2) ∧
    (∫ t in (-4 : ℝ)..(-1 / 2), ∫ x, macroJacobianTimeCutoff t *
        (|metricScalarAt (X.data.S.base.metric t) x| *
          splitPrefixRegularizedJacobianGen X y (Fin.last k) β t x) *
        Real.exp (α * kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint x)
        ∂conjugateKernelMeasure X.data.S.base.metric X.kernel 0 X.data.basepoint t) ≤
      Real.sqrt ((Module.finrank ℝ E : ℝ) * δ) *
          Real.sqrt (chargeMassWeightConstantGen (Module.finrank ℝ E) A) +
        Real.sqrt (7 / 2 * P) * Real.sqrt (chargeMassWeightConstantGen (Module.finrank ℝ E) A) := by
  let g := X.data.S.base.metric
  let K := X.kernel
  let a := X.kernelStart
  let p := X.data.basepoint
  let D := Icc (-4 : ℝ) (-1 / 2)
  let ν := fun t => conjugateKernelMeasure g K 0 p t
  let U := splitPrefixRegularizedJacobianGen X y (Fin.last k) β
  let R := fun t x => metricScalarAt (g t) x
  let w := fun t x => Real.exp (α * kernelPotential g K t 0 p x)
  let F := fun t x => macroJacobianTimeCutoff t * (|R t x| * U t x) * w t x
  have hK : IsEvolvingHeatKernel g a 0 K := by simpa only [htime] using X.isKernel
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hinv : 8 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ.2]
  have haδ : a ≤ -δ⁻¹ := by
    simpa only [splittingStart, one_pow, mul_one, zero_sub] using ha
  have ha8 : a ≤ -8 := by linarith only [haδ, hinv]
  have hDtime : D ⊆ Icc a 0 := fun t ht =>
    ⟨by linarith only [ha8, ht.1], by linarith only [ht.2]⟩
  have hbefore : D ⊆ Ico a 0 := fun t ht => ⟨(hDtime ht).1, by linarith only [ht.2]⟩
  have hsub : D ⊆ Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) := by
    intro t ht
    simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub]
    constructor <;> linarith only [ht.1, ht.2, hinv, hδ.2]
  have hgD : LocallySmoothOn g D := (show LocallySmoothOn g (Icc a 0) from hg).mono hDtime
  have hf : ∀ i, ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (Function.uncurry (splitPrefixCoordinatesGen y (Fin.last k) i))
      (D ×ˢ (univ : Set X.data.M)) :=
    fun i => (hy.smooth _).mono (prod_mono hsub Subset.rfl)
  have hU : ContinuousOn (Function.uncurry U) (D ×ˢ univ) :=
    (regularizedPrefixJacobianGen_contMDiffOn g (splitPrefixCoordinatesGen y (Fin.last k))
      hgD hf hβ).continuousOn
  have hmetric := hg.contMDiffOn.mono (prod_mono hDtime Subset.rfl)
  have hRc : ContinuousOn (Function.uncurry R) (D ×ˢ univ) :=
    (contMDiffOn_scalar_of_joint_metric_normed g hmetric).continuousOn
  have hf0 := (kernelPotential_contMDiffOn_earlier hK le_rfl p).mono
    (prod_mono hbefore Subset.rfl)
  have hwc : ContinuousOn (Function.uncurry w) (D ×ˢ univ) :=
    Real.continuous_exp.comp_continuousOn (hf0.continuousOn.const_mul α)
  have hχc : ContinuousOn (fun z : ℝ × X.data.M => macroJacobianTimeCutoff z.1) (D ×ˢ univ) :=
    (macroJacobianTimeCutoff_contDiff.continuous.comp continuous_fst).continuousOn
  have hFc : ContinuousOn (Function.uncurry F) (D ×ˢ univ) :=
    ((hχc.mul (hRc.abs.mul hU)).mul hwc).congr fun _ _ => rfl
  have hUc : ContinuousOn (Function.uncurry fun t x => U t x - 1) (D ×ˢ univ) :=
    (hU.sub continuousOn_const).congr fun _ _ => rfl
  have hVc : ContinuousOn (Function.uncurry fun t x => R t x * w t x) (D ×ˢ univ) :=
    (hRc.mul hwc).congr fun _ _ => rfl
  -- the two Cauchy–Schwarz bounds
  have hUmean : ContinuousOn (fun t => ∫ x, (U t x - 1) ^ 2 ∂ν t) D :=
    hK.continuousOn_conjugate_moving_integral hg (by linarith only [ha8] : a < 0) le_rfl p
      hDtime _ ((hUc.pow 2).congr fun _ _ => rfl)
  have hu2 : (∫ t in (-4 : ℝ)..(-1 / 2), ∫ x, (U t x - 1) ^ 2 ∂ν t) ≤ 7 / 2 * P := by
    have hh := intervalIntegral.integral_mono_on (μ := volume)
      (by norm_num : (-4 : ℝ) ≤ -1 / 2)
      (hUmean.intervalIntegrable_of_Icc (by norm_num)) intervalIntegrable_const hP
    rw [intervalIntegral.integral_const] at hh
    simpa only [smul_eq_mul, show (-1 / 2 : ℝ) - -4 = 7 / 2 by norm_num] using hh
  have hen := X.chargeMass_weight_energies hn A htime hδ ha hJ hN hstatic hα
  have ha' : X.kernelStart ≤ splittingStart X.time δ 1 := by rw [htime]; exact ha
  have hJ' : Icc X.kernelStart X.time ⊆ X.domain.regular := by rw [htime]; exact hJ
  have hR2 := (X.original_macro_scalar_square_integrable_and_le_gen hn htime hδ ha' hJ'
    hstatic).2
  have hcs0 := X.chargeMass_cauchySchwarz htime (by linarith only [ha8]) hJ R w hRc hwc
    hR2 hen.2.2
  have hcs1 := X.chargeMass_cauchySchwarz htime (by linarith only [ha8]) hJ
    (fun t x => U t x - 1) (fun t x => R t x * w t x) hUc hVc hu2 hen.2.1
  have hFmean : ContinuousOn (fun t => ∫ x, F t x ∂ν t) D :=
    hK.continuousOn_conjugate_moving_integral hg (by linarith only [ha8] : a < 0) le_rfl p
      hDtime F hFc
  have hspace (t : ℝ) (ht : t ∈ D) : (∫ x, F t x ∂ν t) ≤
      (∫ x, |R t x * w t x| ∂ν t) + ∫ x, |(U t x - 1) * (R t x * w t x)| ∂ν t := by
    let : IsProbabilityMeasure (ν t) := hK.isProbabilityMeasure_conjugate
      (hDtime ht).1 (hDtime ht).2 le_rfl p
    have hiF := (continuousOn_univ.mp (hFc.uncurry_left t ht)).integrable_of_hasCompactSupport
      (μ := ν t) (HasCompactSupport.of_compactSpace _)
    have hc0 : ContinuousOn (Function.uncurry fun t x => |R t x * w t x|) (D ×ˢ univ) :=
      (hRc.mul hwc).abs.congr fun _ _ => rfl
    have hc1 : ContinuousOn (Function.uncurry fun t x => |(U t x - 1) * (R t x * w t x)|)
        (D ×ˢ univ) := (hUc.mul hVc).abs.congr fun _ _ => rfl
    have hi0 : Integrable (fun x => |R t x * w t x|) (ν t) :=
      (continuousOn_univ.mp (hc0.uncurry_left t ht)).integrable_of_hasCompactSupport
        (μ := ν t) (HasCompactSupport.of_compactSpace _)
    have hi1 : Integrable (fun x => |(U t x - 1) * (R t x * w t x)|) (ν t) :=
      (continuousOn_univ.mp (hc1.uncurry_left t ht)).integrable_of_hasCompactSupport
        (μ := ν t) (HasCompactSupport.of_compactSpace _)
    rw [← integral_add hi0 hi1]
    refine integral_mono hiF (hi0.add hi1) fun x => ?_
    have hχ := macroJacobianTimeCutoff_mem_Icc t
    have hw0 : 0 ≤ w t x := Real.exp_nonneg _
    have hU0 : 0 ≤ U t x := Real.sqrt_nonneg _
    have hR0 := abs_nonneg (R t x)
    have hdiff := le_abs_self (U t x - 1)
    change macroJacobianTimeCutoff t * (|R t x| * U t x) * w t x ≤
      |R t x * w t x| + |(U t x - 1) * (R t x * w t x)|
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hw0]
    have h1 : macroJacobianTimeCutoff t * (|R t x| * U t x) * w t x ≤
        |R t x| * U t x * w t x := by
      have h0 : 0 ≤ |R t x| * U t x * w t x := by positivity
      nlinarith only [h0, hχ.2]
    have h2 : |R t x| * U t x * w t x ≤ |R t x| * w t x * (1 + |U t x - 1|) := by
      have h0 : 0 ≤ |R t x| * w t x := by positivity
      nlinarith only [h0, hdiff]
    nlinarith only [h1, h2]
  have hi0 : IntervalIntegrable (fun t => ∫ x, |R t x * w t x| ∂ν t) volume (-4) (-1 / 2) :=
    hcs0.1
  have hi1 : IntervalIntegrable (fun t => ∫ x, |(U t x - 1) * (R t x * w t x)| ∂ν t)
      volume (-4) (-1 / 2) := hcs1.1
  have hmono := intervalIntegral.integral_mono_on (by norm_num : (-4 : ℝ) ≤ -1 / 2)
    (hFmean.intervalIntegrable_of_Icc (by norm_num)) (hi0.add hi1) hspace
  rw [intervalIntegral.integral_add hi0 hi1] at hmono
  refine ⟨hFmean.intervalIntegrable_of_Icc (by norm_num), ?_⟩
  exact hmono.trans (add_le_add hcs0.2 hcs1.2)

end RicciFlow.Bamler.Structure
