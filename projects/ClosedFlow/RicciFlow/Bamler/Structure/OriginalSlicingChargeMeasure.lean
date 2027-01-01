/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.OriginalSlicingChargeBound
import RicciFlow.Geometry.Operator.OrderedDifferentialForm.SlicingChargeContinuity
import RicciFlow.Analysis.Heat.Evolving.ConjugateSpacetimeCharge

/-! # A derived finite ordinary charge on the original row

The measure is in spatial-time order for actual P-star Vitali selection.
There is one measure on the fixed macroscopic band, independent of the
chosen stopping windows and cover centers. Its mass budget is derived
from the original splitting, entropy and staticity tests.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Parabolic.Energy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Geometry.Operator
open scoped Manifold ContDiff ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
private local instance (X : ClosedUnitRicciSource.{u} E) :
    MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) :
    BorelSpace X.data.M := ⟨rfl⟩

/-- The explicit common mass budget, tending to zero with both positive
parameters. All constants depend only on the original entropy budget. -/
def originalSlicingChargeMassBound (A δ β : ℝ) : ℝ :=
  4 * Real.sqrt (8 * δ) * Real.sqrt (385 * Real.sqrt (Real.exp 44)) +
    2 * Real.sqrt ((7 / 2 : ℝ) * (1458 * Real.sqrt (36 * δ) + 2 * β ^ 2)) *
      Real.sqrt (macroAdjointL2Constant A (3 * timeCutoffDerivConstant)) +
    (Real.sqrt (4 * δ) +
      Real.sqrt ((7 / 2 : ℝ) * (1458 * Real.sqrt (36 * δ) + 2 * β ^ 2))) *
      Real.sqrt (macroAdjointL2Constant A 0)

/-- Regularization below a fixed positive cap never enlarges the explicit
mass budget beyond the budget at that cap. -/
theorem originalSlicingChargeMassBound_mono_regularization
    (A δ : ℝ) {β γ : ℝ} (hβ : 0 ≤ β) (hβγ : β ≤ γ) :
    originalSlicingChargeMassBound A δ β ≤ originalSlicingChargeMassBound A δ γ := by
  unfold originalSlicingChargeMassBound
  gcongr

/-- The quantitative mass vanishes when the original splitting error and
positive Jacobian regularization tend to zero, on any original row filter. -/
theorem tendsto_originalSlicingChargeMassBound_zero
    {ι : Type*} {l : Filter ι} (A : ℝ) {δ β : ι → ℝ}
    (hδ : Filter.Tendsto δ l (nhds 0)) (hβ : Filter.Tendsto β l (nhds 0)) :
    Filter.Tendsto (fun i => originalSlicingChargeMassBound A (δ i) (β i)) l (nhds 0) := by
  have hc : Continuous (fun z : ℝ × ℝ => originalSlicingChargeMassBound A z.1 z.2) := by
    unfold originalSlicingChargeMassBound
    fun_prop
  have hh := hc.continuousAt.tendsto.comp (hδ.prodMk_nhds hβ)
  simpa only [Function.comp_def, originalSlicingChargeMassBound, mul_zero,
    Real.sqrt_zero, zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero, zero_add] using hh

/-- The original row's ordinary charge, with the fixed band retained in
every heat residual. No stopping radius occurs in this definition. -/
def ClosedUnitRicciSource.slicingChargeMeasure (X : ClosedUnitRicciSource.{u} E)
    (y : Fin 2 → ℝ → X.data.M → ℝ) (α β : ℝ) : Measure (X.data.M × ℝ) :=
  conjugateSpacetimeChargeMeasure X.data.S.base.metric X.kernel 0 X.data.basepoint
    (-4) (-1 / 2) (fun t x => macroJacobianTimeCutoff t *
      twoCoordinateSlicingCharge X.data.S.base.metric y β t x *
      Real.exp (α * kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint x))

/-- The actual original tests produce one finite positive ordinary
spacetime measure and the quantitative small total mass required by
charged Vitali. No mass or measurability supplier is assumed. -/
theorem ClosedUnitRicciSource.original_slicing_charge_measure_finite_and_le
    (hdim : Module.finrank ℝ E = 4) (A : ℝ) (X : ClosedUnitRicciSource.{u} E)
    (htime : X.time = 0) {δ α β : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 512))
    (ha : X.kernelStart ≤ splittingStart X.time δ 1)
    (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular)
    (hN : -A ≤ X.entropy) (hstatic : X.almostStatic δ)
    (y : Fin 2 → ℝ → X.data.M → ℝ)
    (hy : IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y)
    (hα : α ∈ Icc (0 : ℝ) (1 / 30720)) (hβ : 0 < β) :
    IsFiniteMeasure (X.slicingChargeMeasure y α β) ∧
      X.slicingChargeMeasure y α β univ ≤
        ENNReal.ofReal (originalSlicingChargeMassBound A δ β) := by
  let g := X.data.S.base.metric
  let a := X.kernelStart
  let D := Icc (-4 : ℝ) (-1 / 2)
  let F := fun t x => macroJacobianTimeCutoff t * twoCoordinateSlicingCharge g y β t x *
    Real.exp (α * kernelPotential g X.kernel t 0 X.data.basepoint x)
  have hK : IsEvolvingHeatKernel g a 0 X.kernel := by
    simpa only [g, a, htime] using X.isKernel
  have hJ' : Icc a 0 ⊆ X.domain.regular := by simpa only [a, htime] using hJ
  have hinv : 8 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ.2]
  have ha8 : a ≤ -8 := by
    have hh := ha
    simp only [splittingStart, htime, one_pow, mul_one, zero_sub] at hh
    change a ≤ _ at hh
    linarith only [hh, hinv]
  have hDtime : D ⊆ Icc a 0 := fun t ht =>
    ⟨by linarith only [ha8, ht.1], by linarith only [ht.2]⟩
  have hbefore : D ⊆ Ico a 0 := fun t ht => ⟨(hDtime ht).1, by linarith only [ht.2]⟩
  have hsub : D ⊆ Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) := by
    intro t ht
    simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub]
    constructor <;> linarith only [ht.1, ht.2, hinv, hδ.2]
  have hys (i : Fin 2) := (hy.smooth i).mono (prod_mono hsub Subset.rfl)
  have hQc := X.data.isSolution.twoCoordinateSlicingCharge_continuousOn y
    (hDtime.trans hJ') hys hβ
  have hfc := (kernelPotential_contMDiffOn_earlier hK le_rfl X.data.basepoint).continuousOn.mono
    (prod_mono hbefore Subset.rfl)
  have hχc : ContinuousOn (fun z : ℝ × X.data.M => macroJacobianTimeCutoff z.1)
      (D ×ˢ univ) :=
    (macroJacobianTimeCutoff_contDiff.continuous.comp continuous_fst).continuousOn
  have hFc : ContinuousOn (Function.uncurry F) (D ×ˢ univ) :=
    ((hχc.mul hQc).mul (Real.continuous_exp.comp_continuousOn (hfc.const_mul α))).congr
      (fun _ _ => rfl)
  have hbound := X.original_slicing_charge_integrable_and_le hdim A htime hδ ha hJ hN
    hstatic y hy hα hβ
  have hF0 (t : ℝ) (ht : t ∈ D) (x : X.data.M) : 0 ≤ F t x :=
    mul_nonneg (mul_nonneg (macroJacobianTimeCutoff_mem_Icc t).1 (hbound.1 t ht x))
      (Real.exp_pos _).le
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ'
  have hfinite := hK.conjugateSpacetimeChargeMeasure_isFiniteMeasure hg
    (by linarith only [ha8] : a < -4) (by norm_num : (-4 : ℝ) ≤ -1 / 2)
    (by norm_num : (-1 / 2 : ℝ) < 0) X.data.basepoint F hFc hF0
  refine ⟨hfinite, ?_⟩
  change conjugateSpacetimeChargeMeasure g X.kernel 0 X.data.basepoint (-4) (-1 / 2) F univ ≤ _
  rw [hK.conjugateSpacetimeChargeMeasure_univ hg
    (by linarith only [ha8] : a < -4) (by norm_num : (-4 : ℝ) ≤ -1 / 2)
    (by norm_num : (-1 / 2 : ℝ) < 0) X.data.basepoint F hFc hF0]
  exact ENNReal.ofReal_le_ofReal hbound.2.2
end RicciFlow.Bamler.Structure
