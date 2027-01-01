/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.PotentialSublevelEntropy
import RicciFlow.Bamler.Entropy.KernelUpperFromLowerData

/-! # The actual unit-band potential bound and large-scale oscillation

The original scalar/static and entropy data give a uniform kernel bound on
`[-2,-1]`. Its exact logarithmic normalization bounds `exp(-f/4)`. Consequently
large slicing scales need no deep-entropy input or local chart: the global
bound supplies the quarter-power oscillation with a fixed positive scale cap.
-/
set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Bamler.HeatKernelBootstrap
open scoped Manifold ContDiff
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- One dimensional/entropy bound, fixed before the row, pole and point. -/
def unitPotentialCutoffBound (A : ℝ) : ℝ :=
  Real.exp ((Real.log (kernelBound 4 2) + A + 10 + 2 * Real.log (8 * Real.pi)) / 4)

theorem unitPotentialCutoffBound_pos (A : ℝ) : 0 < unitPotentialCutoffBound A := Real.exp_pos _

/-- Bamler I supplies the actual unit-band kernel upper bound. The age-two
entropy input is derived from the original age-one bound and scalar lower
bound; it is not an additional premise. -/
theorem ClosedUnitRicciSource.kernel_bounds_on_unit_past_band
    (hdim : Module.finrank ℝ E = 4) (A : ℝ) (X : ClosedUnitRicciSource.{u} E)
    (htime : X.time = 0) {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 4))
    (ha : X.kernelStart ≤ splittingStart X.time δ 1)
    (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular)
    (hN : -A ≤ X.entropy) (hstatic : X.almostStatic δ)
    {t : ℝ} (ht : t ∈ Icc (-2 : ℝ) (-1)) (y : X.data.M) :
    0 < X.kernel X.data.basepoint 0 y t ∧
      X.kernel X.data.basepoint 0 y t ≤ kernelBound 4 2 * Real.exp (A + 10) := by
  let S := X.data.S
  let K := X.kernel
  let p := X.data.basepoint
  let a := X.kernelStart
  have hn : 0 < Module.finrank ℝ E := by omega
  have hK : IsEvolvingHeatKernel S.base.metric a 0 K := by
    simpa only [S, K, a, htime] using X.isKernel
  have hJ' : Icc a 0 ⊆ X.domain.regular := by simpa only [a, htime] using hJ
  have hflow : Ioo a 0 ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hJ'
  have hcarrier : Icc a 0 ⊆ X.domain.carrier := hJ'.trans X.domain.regular_subset
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ'
  have hinv : 4 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ.2]
  have ha4 : a ≤ -4 := by
    have hh := ha
    simp only [splittingStart, htime, one_pow, mul_one, zero_sub] at hh
    dsimp only [a]
    linarith only [hh, hinv]
  have hR (s : ℝ) (hs : s ∈ Icc (-2 : ℝ) (-1)) (x : X.data.M) :
      -1 ≤ metricScalarAt (S.base.metric s) x := by
    have hband : s ∈ Icc (splittingStart X.time δ 1) (splittingEnd X.time δ 1) := by
      simp only [splittingStart, splittingEnd, htime, one_pow, mul_one, zero_sub]
      constructor <;> linarith only [hs.1, hs.2, hinv, hδ.2]
    have hh := hstatic.scalar_lower s hband x
    simp only [inv_one, one_pow, mul_one] at hh
    exact (by linarith only [hδ.2] : (-1 : ℝ) ≤ -δ).trans hh
  have hN2 : -(A + 10) ≤ pointedNashEntropy S.base.metric K (-2) 0 p := by
    have hh := pointedNashEntropy_two_scale S X.data.isSolution hK hg le_rfl hflow hcarrier
      hn (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ 2)
      (by linarith only [ha4] : (2 : ℝ) ≤ 0 - a) p
      (fun x => show (-1 : ℝ) ≤ S.scalar (0 - 2) x by
        simpa only [SolutionOn.scalar, SolutionFamily.scalar, zero_sub] using
          hR (-2) (by norm_num) x)
    simp only [SolutionOn.family, hdim, Nat.cast_ofNat, div_one, zero_sub] at hh
    have hq : (2 : ℝ) * (1 - 2 * (-1) / 4 * (2 - 1)) ≤ 6 := by norm_num
    have hlog := (Real.log_le_log hh.1 hq).trans
      (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6))
    have hN1 : -A ≤ pointedNashEntropy S.base.metric K (-1) 0 p := by
      simpa only [ClosedUnitRicciSource.entropy, htime, zero_sub, S, K, p] using hN
    norm_num only [show (4 : ℝ) / 2 = 2 by norm_num] at hh hlog
    linarith only [hh.2.1, hlog, hN1]
  have hbound := kernel_le_on_interval_of_entropy_lower S X.data.isSolution hK hg hflow hcarrier
    (by linarith only [ha4] : a ≤ -2) (by norm_num : (-1 : ℝ) < 0) le_rfl hn hR
    (by norm_num : (0 : ℝ) ≤ 2) (by intro s hs; linarith only [hs.1])
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ 0 - (-1)) p hN2
  refine ⟨hK.positive t 0 (by linarith only [ha4, ht.1]) (by linarith only [ht.2]) le_rfl p y, ?_⟩
  simpa only [S, K, p, hdim, Nat.cast_ofNat, Real.one_rpow, div_one] using hbound t ht y

/-- The original supplied kernel potential has a fixed global cutoff bound
on the entire slicing band. No Gaussian center or kernel bound is supplied. -/
theorem ClosedUnitRicciSource.potential_cutoff_le_on_unit_past_band
    (hdim : Module.finrank ℝ E = 4) (A : ℝ) (X : ClosedUnitRicciSource.{u} E)
    (htime : X.time = 0) {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 4))
    (ha : X.kernelStart ≤ splittingStart X.time δ 1)
    (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular)
    (hN : -A ≤ X.entropy) (hstatic : X.almostStatic δ)
    {t : ℝ} (ht : t ∈ Icc (-2 : ℝ) (-1)) (y : X.data.M) :
    0 < Real.exp (-kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint y / 4) ∧
      Real.exp (-kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint y / 4) ≤
        unitPotentialCutoffBound A := by
  obtain ⟨hkpos, hkbound⟩ := ClosedUnitRicciSource.kernel_bounds_on_unit_past_band
    hdim A X htime hδ ha hJ hN hstatic ht y
  have hC := kernelBound_pos (by norm_num : 0 < 4) (by norm_num : (0 : ℝ) ≤ 2)
  have hlogK := Real.log_le_log hkpos hkbound
  rw [Real.log_mul hC.ne' (Real.exp_ne_zero _), Real.log_exp] at hlogK
  have hτ : 0 < 0 - t := by linarith only [ht.2]
  have hD : 0 < 4 * Real.pi * (0 - t) := by positivity
  have hDupper : 4 * Real.pi * (0 - t) ≤ 8 * Real.pi := by
    nlinarith only [ht.1, Real.pi_pos]
  have hlogD := Real.log_le_log hD hDupper
  refine ⟨Real.exp_pos _, ?_⟩
  unfold unitPotentialCutoffBound
  apply Real.exp_le_exp.mpr
  simp only [kernelPotential, hdim, Nat.cast_ofNat]
  linarith only [hlogK, hlogD]

/-- Above any fixed positive physical scale cap, the actual global kernel
bound gives the quarter-power oscillation, with no spatial restriction. -/
theorem ClosedUnitRicciSource.potential_cutoff_oscillation_le_above_scale_cap
    (hdim : Module.finrank ℝ E = 4) (A : ℝ) (X : ClosedUnitRicciSource.{u} E)
    (htime : X.time = 0) {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 4))
    (ha : X.kernelStart ≤ splittingStart X.time δ 1)
    (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular)
    (hN : -A ≤ X.entropy) (hstatic : X.almostStatic δ)
    {t : ℝ} (ht : t ∈ Icc (-2 : ℝ) (-1)) (x y : X.data.M)
    {hstar h : ℝ} (hstarpos : 0 < hstar) (hh : hstar ≤ h) :
    |Real.exp (-kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint x / 4) -
      Real.exp (-kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint y / 4)| ≤
        (unitPotentialCutoffBound A / hstar ^ (1 / 4 : ℝ)) * h ^ (1 / 4 : ℝ) := by
  have hx := ClosedUnitRicciSource.potential_cutoff_le_on_unit_past_band
    hdim A X htime hδ ha hJ hN hstatic ht x
  have hy := ClosedUnitRicciSource.potential_cutoff_le_on_unit_past_band
    hdim A X htime hδ ha hJ hN hstatic ht y
  have hbase : |Real.exp
      (-kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint x / 4) -
      Real.exp (-kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint y / 4)| ≤
        unitPotentialCutoffBound A := by
    apply abs_le.mpr
    constructor <;> linarith only [hx.1, hx.2, hy.1, hy.2]
  have hp := Real.rpow_pos_of_pos hstarpos (1 / 4 : ℝ)
  have hpow := Real.rpow_le_rpow hstarpos.le hh (by norm_num : (0 : ℝ) ≤ 1 / 4)
  calc
    _ ≤ unitPotentialCutoffBound A := hbase
    _ = (unitPotentialCutoffBound A / hstar ^ (1 / 4 : ℝ)) * hstar ^ (1 / 4 : ℝ) :=
      (div_mul_cancel₀ _ hp.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow
      (div_nonneg (unitPotentialCutoffBound_pos A).le hp.le)

end RicciFlow.Bamler.Structure
