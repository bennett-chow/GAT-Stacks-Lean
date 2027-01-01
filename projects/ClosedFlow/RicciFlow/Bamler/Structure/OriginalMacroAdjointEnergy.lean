/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.SplitStaticCounterexamples
import RicciFlow.Bamler.Structure.ImprovedL2Integral
import RicciFlow.Bamler.Entropy.NashDoubling
import RicciFlow.Geometry.Operator.IntrinsicHessian

/-! # Original-row energy for the weighted Jacobian adjoint pairing

The original unit entropy and literal static scalar floor give the entropy
at age eight. The existing improved energy theorem then controls the actual
Ricci square and fourth potential gradient with the SAME original kernel,
on a fixed band containing the macroscopic cutoff. No deep entropy or
weighted energy estimate is supplied by the caller.
Bamler III arXiv:2009.03243v2, `eq_square_omega_Kato_Lp_bound` and the
weighted integration following `eq_int_tauR_computation`.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- An admitted past age inherits a quantitative entropy bound from the
original unit budget and original static scalar floor. -/
theorem ClosedUnitRicciSource.entropy_lower_at_unit_past_age
    (hdim : Module.finrank ℝ E = 4) (A : ℝ) (X : ClosedUnitRicciSource.{u} E)
    (htime : X.time = 0) {δ L : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 8))
    (ha : X.kernelStart ≤ splittingStart X.time δ 1)
    (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular)
    (hN : -A ≤ X.entropy) (hstatic : X.almostStatic δ)
    (hL : L ∈ Icc (1 : ℝ) δ⁻¹) :
    -(A + 2 * Real.log (L * (L + 1) / 2)) ≤
      pointedNashEntropy X.data.S.base.metric X.kernel (-L) 0 X.data.basepoint := by
  let S := X.data.S
  let K := X.kernel
  let a := X.kernelStart
  have hK : IsEvolvingHeatKernel S.base.metric a 0 K := by
    simpa only [S, K, a, htime] using X.isKernel
  have hJ' : Icc a 0 ⊆ X.domain.regular := by simpa only [a, htime] using hJ
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ'
  have hflow : Ioo a 0 ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hJ'
  have hcarrier : Icc a 0 ⊆ X.domain.carrier := hJ'.trans X.domain.regular_subset
  have ha' : a ≤ -δ⁻¹ := by
    simpa only [a, splittingStart, htime, one_pow, mul_one, zero_sub] using ha
  have hLband : -L ∈ Icc (splittingStart X.time δ 1) (splittingEnd X.time δ 1) := by
    simp only [splittingStart, splittingEnd, htime, one_pow, mul_one, zero_sub]
    constructor <;> linarith only [hL.1, hL.2, hδ.2]
  have hscalar (x : X.data.M) : (-1 : ℝ) ≤ S.scalar (0 - L) x := by
    have hh := hstatic.scalar_lower (-L) hLband x
    simp only [one_pow, inv_one, mul_one] at hh
    change -δ ≤ S.scalar (-L) x at hh
    simp only [zero_sub]
    exact (by linarith only [hδ.2] : (-1 : ℝ) ≤ -δ).trans hh
  have hcomp := pointedNashEntropy_two_scale S X.data.isSolution hK hg le_rfl hflow
    hcarrier (by omega : 0 < Module.finrank ℝ E) (by norm_num : (0 : ℝ) < 1)
    hL.1 (by linarith only [ha', hL.2] : L ≤ 0 - a) X.data.basepoint hscalar
  have hformula : L / (1 : ℝ) *
      (1 - (2 * (-1) / (Module.finrank ℝ E : ℝ)) * (L - 1)) = L * (L + 1) / 2 := by
    rw [hdim]
    norm_num only [Nat.cast_ofNat]
    ring
  rw [hformula] at hcomp
  have hdimhalf : (Module.finrank ℝ E : ℝ) / 2 = 2 := by rw [hdim]; norm_num
  have hlower := hcomp.2.1
  rw [hdimhalf] at hlower
  have hunit : -A ≤ pointedNashEntropy S.base.metric K (0 - 1) 0 X.data.basepoint := by
    simpa only [ClosedUnitRicciSource.entropy, S, K, htime] using hN
  simp only [zero_sub, SolutionOn.family_metric] at hunit hlower
  change -(A + 2 * Real.log (L * (L + 1) / 2)) ≤
    pointedNashEntropy S.base.metric K (-L) 0 X.data.basepoint
  linarith only [hunit, hlower]

/-- The complete native improved density on the fixed physical macroscopic
band, with deep entropy derived from the original unit tests. -/
theorem ClosedUnitRicciSource.original_macro_adjoint_energy_integrable_and_le
    (hdim : Module.finrank ℝ E = 4) (A : ℝ) (X : ClosedUnitRicciSource.{u} E)
    (htime : X.time = 0) {δ α : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 8))
    (ha : X.kernelStart ≤ splittingStart X.time δ 1)
    (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular)
    (hN : -A ≤ X.entropy) (hstatic : X.almostStatic δ)
    (hα : α ∈ Icc (0 : ℝ) (1 / 30720)) :
    let ν := fun t => conjugateKernelMeasure X.data.S.base.metric X.kernel 0 X.data.basepoint t
    let F := fun t =>
      let f := kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint
      let q := normGradSqFun (X.data.S.base.metric t) f
      ∫ x, ((-t) * normSq0S (X.data.S.base.metric t) x 2
          (metricRicciAt (X.data.S.base.metric t) x) +
        (-t) * normSq0S (X.data.S.base.metric t) x 2
          (hessTensorAt (X.data.S.base.metric t) f x) +
        q x + (-t) * q x ^ 2 + (1 / (-t)) * Real.exp (α * f x) + 1 / (-t)) *
        Real.exp (2 * α * f x) ∂ν t
    IntervalIntegrable F volume (-22 / 5) (-2 / 5) ∧
      (∫ t in (-22 / 5)..(-2 / 5), F t) ≤
        improvedL2TimeConstant 4 (A + 2 * Real.log 36) * |Real.log (1 / 10)| := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hinv : 8 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ.2]
  have hN8 := X.entropy_lower_at_unit_past_age hdim A htime hδ ha hJ hN hstatic
    (show (8 : ℝ) ∈ Icc (1 : ℝ) δ⁻¹ from ⟨by norm_num, hinv⟩)
  norm_num only [show (8 : ℝ) * (8 + 1) / 2 = 36 by norm_num] at hN8
  let S := X.data.S
  let K := X.kernel
  let a := X.kernelStart
  have hK : IsEvolvingHeatKernel S.base.metric a 0 K := by
    simpa only [S, K, a, htime] using X.isKernel
  have hJ' : Icc a 0 ⊆ X.domain.regular := by simpa only [a, htime] using hJ
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ'
  have hflow : Ioo a 0 ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hJ'
  have hcarrier : Icc a 0 ⊆ X.domain.carrier := hJ'.trans X.domain.regular_subset
  have ha8 : a ≤ -8 := by
    have hh := ha
    simp only [splittingStart, htime, one_pow, mul_one, zero_sub] at hh
    change a ≤ _ at hh
    linarith only [hh, hinv]
  have hα' : α ∈ Icc (0 : ℝ)
      (1 / (5120 * ((Module.finrank ℝ E : ℝ) + 2))) := by
    convert hα using 1; norm_num [hdim]
  have hage : (0 : ℝ) - 2 * (2 : ℝ) ^ 2 = -8 := by norm_num
  have hNbudget : -(A + 2 * Real.log 36) ≤
      pointedNashEntropy S.base.metric K (0 - 2 * (2 : ℝ) ^ 2) 0 X.data.basepoint := by
    rw [hage]
    exact hN8
  have hh := improved_weighted_energy_integrable_and_le_log S X.data.isSolution
    (T := 0) (r := 2) (θ := 1 / 10) (α := α) (Y := A + 2 * Real.log 36)
    hflow hcarrier hg hK (by norm_num; exact ha8 : a ≤ 0 - 2 * (2 : ℝ) ^ 2)
    (by norm_num : (0 : ℝ) < 2) le_rfl
    (show (1 / 10 : ℝ) ∈ Ioc (0 : ℝ) (1 / 2) from ⟨by norm_num, by norm_num⟩)
    X.data.basepoint hα' hNbudget
  have hs : (0 : ℝ) - (11 / 10) * (2 : ℝ) ^ 2 = -22 / 5 := by norm_num
  have hd : (0 : ℝ) - (1 / 10) * (2 : ℝ) ^ 2 = -2 / 5 := by norm_num
  rw [hs, hd] at hh
  simpa only [S, K, hdim, zero_sub] using hh

end RicciFlow.Bamler.Structure
