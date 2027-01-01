/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenShiftedSplittingGram
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenFullPassingBranch
import RicciFlow.Bamler.Structure.SplittingIntegral
import RicciFlow.Analysis.Heat.Evolving.ConservedMean

/-! # Shifted strong splitting on original rows for `k = n - 2` coordinates

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Cl_splitting_macr_scale`. This file
proves the input `SplitShiftedStrongSplittingStatementGen E n` of
`Prop173FloorSelectionGenFullPassingBranch` by porting the dimension-four proof
`exists_original_row_shifted_strong_splitting_threshold` (`ShiftedStrongSplitting`) to
`0 < finrank ℝ E`, over the dimension-`n` Gram inheritance of
`Prop173FloorSelectionGenShiftedSplittingGram`. The number of coordinates was already
arbitrary; only the dimensional constants change.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- Dimension `n` form of `exists_original_row_shifted_strong_splitting_threshold`: a
threshold depending on the entropy and potential budgets, the tolerance and the dimension
produces centered strong coordinates at every retained pole. -/
theorem exists_original_row_shifted_strong_splitting_threshold_gen
    (hn : 0 < Module.finrank ℝ E) (A F : ℝ) {γ : ℝ} (hγ : γ ∈ Ioc (0 : ℝ) (1 / 10)) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 / 512 ∧
    ∀ (X : ClosedUnitRicciSource.{u} E), X.time = 0 →
    ∀ δ ∈ Ioc (0 : ℝ) δ₀,
    X.kernelStart ≤ splittingStart X.time δ 1 →
    Icc X.kernelStart X.time ⊆ X.domain.regular →
    -A ≤ X.entropy → X.almostStatic δ →
    ∀ (k : ℕ) (y : Fin k → ℝ → X.data.M → ℝ),
    IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y →
    ∀ t ∈ Icc (-2 : ℝ) (-1), ∀ q : X.data.M,
    Real.exp (-F / 4) / 2 ≤
      Real.exp (-kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint q / 4) →
    IsStrongSplittingMap X.data.S.base.metric X.kernel t γ 1 q
      (fun i s x => y i s x - y i t q) := by
  let M := 2 + γ⁻¹
  let ε := (3 + γ⁻¹)⁻¹
  let L := γ⁻¹ - γ
  let C := shiftedStrongGramTransferConstantGen (Module.finrank ℝ E) A F γ
  let error := fun δ : ℝ => L * C *
    Real.sqrt (Real.sqrt (9 * δ * (3 + γ⁻¹)) * (3 : ℝ) ^ (3 + γ⁻¹))
  have hγinv : 0 < γ⁻¹ := inv_pos.mpr hγ.1
  have hM : 0 < M := by dsimp only [M]; linarith only [hγinv]
  have hε : 0 < ε := by dsimp only [ε]; positivity
  let cap := min (1 / 512 : ℝ) (min (ε ^ 2 / 32) M⁻¹)
  have hcap : 0 < cap := lt_min (by norm_num)
    (lt_min (by positivity) (inv_pos.mpr hM))
  have hc : Continuous error := by dsimp only [error]; fun_prop
  have hz : error 0 = 0 := by
    simp only [error, mul_zero, Real.sqrt_zero, zero_mul]
  have hlim : Tendsto error (𝓝 0) (𝓝 0) := by
    simpa only [hz] using hc.tendsto 0
  have he : ∀ᶠ δ in 𝓝 (0 : ℝ), error δ < γ := hlim.eventually (gt_mem_nhds hγ.1)
  obtain ⟨ρ, hρ, hbound⟩ := Metric.eventually_nhds_iff.mp he
  let δ₀ := min cap (ρ / 2)
  have hδ₀ : 0 < δ₀ := lt_min hcap (half_pos hρ)
  have hδ₀cap : δ₀ ≤ cap := min_le_left _ _
  have hδ₀max : δ₀ ≤ 1 / 512 := hδ₀cap.trans (min_le_left _ _)
  refine ⟨δ₀, hδ₀, hδ₀max, ?_⟩
  intro X htime δ hδ ha hJ hN hstatic k y hy t ht q hq
  have hδ512 : δ ∈ Ioc (0 : ℝ) (1 / 512) := ⟨hδ.1, hδ.2.trans hδ₀max⟩
  have hsmall : δ ≤ ε ^ 2 / 32 := hδ.2.trans (hδ₀cap.trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hδM : δ ≤ M⁻¹ := hδ.2.trans (hδ₀cap.trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  have hbudget : δ * M ≤ 1 := (le_div_iff₀ hM).mp (by
    simpa only [one_div] using hδM)
  have herr : error δ ≤ γ := by
    apply (hbound ?_).le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hδ.1.le]
    exact (hδ.2.trans (min_le_right _ _)).trans_lt (half_lt_self hρ)
  let S := X.data.S
  let g := S.base.metric
  let K := X.kernel
  let a := X.kernelStart
  let s := splittingStart t γ 1
  let d := splittingEnd t γ 1
  let ν := fun v => conjugateKernelMeasure g K t q v
  have hγ1 : γ < 1 := by linarith only [hγ.2]
  obtain ⟨hsd, hdt⟩ := splitting_time_order (T := t) hγ.1 hγ1 (by norm_num : (0 : ℝ) < 1)
  change s < d at hsd
  change d < t at hdt
  have hst : s < t := hsd.trans hdt
  have hK : IsEvolvingHeatKernel g a 0 K := by
    simpa only [g, S, K, a, htime] using X.isKernel
  have hJ' : Icc a 0 ⊆ X.domain.regular := by simpa only [a, htime] using hJ
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ'
  have haδ : a ≤ -δ⁻¹ := by
    simpa only [a, splittingStart, htime, one_pow, mul_one, zero_sub] using ha
  have hMinv : M ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    nlinarith only [hbudget]
  have hstM : -M ≤ s := by
    dsimp only [s, splittingStart, M]
    simp only [one_pow, mul_one]
    linarith only [ht.1]
  have has : a ≤ s := haδ.trans ((neg_le_neg hMinv).trans hstM)
  have ht0 : t ≤ 0 := by linarith only [ht.2]
  have hfull : Icc s t ⊆ Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) := by
    intro v hv
    simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub]
    constructor <;> linarith only [hv.1, hv.2, hstM, hMinv, ht.2, hδ512.2]
  have htest : Icc s d ⊆ Icc s t := Icc_subset_Icc le_rfl hdt.le
  have hys (i : Fin k) := (hy.smooth i).mono (prod_mono (htest.trans hfull) Subset.rfl)
  have hyh (i : Fin k) (v : ℝ) (hv : v ∈ Icc s d) (x : X.data.M) :=
    (hy.heat i v ((htest.trans hfull) hv) x).mono (htest.trans hfull)
  have hreal (i j : Fin k) :
      1⁻¹ ^ 2 * (∫ v in Icc s d, ∫ x, |(g v).inner x
        (gradientFun (g v) (y i v) x) (gradientFun (g v) (y j v) x) -
        (if i = j then 1 else 0)| ∂ν v) ≤ γ := by
    let P := fun v x => |(g v).inner x (gradientFun (g v) (y i v) x)
      (gradientFun (g v) (y j v) x) - (if i = j then 1 else 0)|
    let Q := C * Real.sqrt (Real.sqrt (9 * δ * (3 + γ⁻¹)) * (3 : ℝ) ^ (3 + γ⁻¹))
    have htimeband : Icc s d ⊆ Icc a t := Icc_subset_Icc has hdt.le
    have hmetric := hg.contMDiffOn.mono
      (prod_mono (htimeband.trans (Icc_subset_Icc le_rfl ht0)) Subset.rfl)
    have hPc : ContinuousOn (Function.uncurry P) (Icc s d ×ˢ univ) := by
      have hG := gradient_pairing_continuousOn_family g hmetric (y i) (y j) (hys i) (hys j)
      exact (hG.sub continuousOn_const).abs
    have hmean := hK.continuousOn_conjugate_moving_integral hg (has.trans_lt hst)
      ht0 q htimeband P hPc
    have hp (v : ℝ) (hv : v ∈ Icc s d) : (∫ x, P v x ∂ν v) ≤ Q := by
      have hv' : v ∈ Icc (t - γ⁻¹) (t - γ) := by
        simpa only [s, d, splittingStart, splittingEnd, one_pow, mul_one] using hv
      exact X.shifted_gram_integral_le_original_error_gen hn A F hγ htime hδ512
        hsmall hbudget ha hJ hN hstatic y hy ht q hq hv' i j
    have hh := intervalIntegral.integral_mono_on hsd.le
      (hmean.intervalIntegrable_of_Icc (μ := volume) hsd.le) intervalIntegrable_const hp
    rw [intervalIntegral.integral_const, smul_eq_mul] at hh
    have hlength : d - s = L := by
      dsimp only [s, d, L, splittingStart, splittingEnd]
      ring
    rw [hlength] at hh
    simp only [inv_one, one_pow, one_mul]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hsd.le]
    exact hh.trans (by simpa only [error, Q, mul_assoc] using herr)
  obtain ⟨v, hv⟩ := exists_strongSplittingMap_sub_const_of_integral_bound hK hg
    has ht0 hγ.1 hγ1 (by norm_num : (0 : ℝ) < 1) q y hys hyh hreal
  have hvEq : v = fun i => y i t q := by
    funext i
    have hfulls := (hy.smooth i).mono (prod_mono hfull Subset.rfl)
    have hfullh (r : ℝ) (hr : r ∈ Icc s t) (x : X.data.M) :=
      (hy.heat i r (hfull hr) x).mono hfull
    have hu := isHeatSolution_of_contMDiffOn g s t (y i) hfulls hfullh
    have hm := hK.integral_heat_solution_eq_pole_value has hst ht0 hu q
      (left_mem_Icc.mpr hst.le)
    have hzero := hv.mean i s (left_mem_Icc.mpr hsd.le)
    let : IsProbabilityMeasure (ν s) := hK.isProbabilityMeasure_conjugate has hst.le ht0 q
    have hi := (continuousOn_univ.mp (hfulls.continuousOn.uncurry_left s
      (left_mem_Icc.mpr hst.le))).integrable_of_hasCompactSupport
        (μ := ν s) (HasCompactSupport.of_compactSpace _)
    have hsubint := integral_sub hi (integrable_const (μ := ν s) (v i))
    change (∫ x, y i s x - v i ∂ν s) =
      (∫ x, y i s x ∂ν s) - (∫ _, v i ∂ν s) at hsubint
    change (∫ x, y i s x - v i ∂ν s) = 0 at hzero
    change (∫ x, y i s x ∂ν s) = y i t q at hm
    rw [hsubint, integral_const, hm] at hzero
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one,
      smul_eq_mul, one_mul] at hzero
    exact (sub_eq_zero.mp hzero).symm
  simpa only [hvEq] using hv
/-- **The shifted strong splitting input for `k = n - 2` coordinates.** Bamler III,
`Cl_splitting_macr_scale`: the threshold of
`exists_original_row_shifted_strong_splitting_threshold_gen` at the potential cutoff `G`. -/
theorem splitShiftedStrongSplittingStatementGen (n : ℕ) :
    SplitShiftedStrongSplittingStatementGen.{u} E n := by
  intro hdim hn2 A G γ hγ
  have hn : 0 < Module.finrank ℝ E := by omega
  obtain ⟨δ₀, hδ₀, -, h⟩ :=
    exists_original_row_shifted_strong_splitting_threshold_gen.{u} hn A G hγ
  refine ⟨δ₀, hδ₀, ?_⟩
  intro X htime δ hδ ha hJ hN hstatic y hy t ht x hx
  have hq : Real.exp (-G / 4) / 2 ≤
      Real.exp (-kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint x / 4) :=
    (half_le_self (Real.exp_pos _).le).trans
      (Real.exp_le_exp.mpr (by linarith only [hx]))
  exact h X htime δ hδ (by rwa [htime]) (by rwa [htime]) hN hstatic (n - 2) y hy t ht x hq

end RicciFlow.Bamler.Structure
