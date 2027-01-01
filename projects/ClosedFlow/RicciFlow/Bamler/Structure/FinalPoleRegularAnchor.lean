/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.FinalPoleSecondMoment
import RicciFlow.Bamler.Variance.KernelBound
import RicciFlow.Geometry.Metric.Variance
import Mathlib.MeasureTheory.Integral.Prod

/-! # Original-row regular-cutoff anchor

The input cutoff is continuous, between zero and one, and has small ORIGINAL
macro defect. Actual final-pole comparison transfers its mass. Genuine kernel
variance and the two strong caloric coordinate moments then select the anchor
on the SAME row, with a dimensional moment bound independent of D.
The cutoff producer from regular convergence charts is not constructed here.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open scoped Manifold ContDiff ENNReal NNReal BigOperators
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual original-row anchor on the positive region of the supplied regular
cutoff. The only small moment parameter is an explicit numeric tolerance in δ;
no shifted Gram bound, coordinate moment, variance or anchor is assumed. -/
theorem IsStrongSplittingMap.exists_original_regular_cutoff_anchor
    (hdim : Module.finrank ℝ E = 4) (Y : ℝ) (D : ℝ≥0)
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} (hS : IsSolutionOn S)
    {K : KernelFunction M} {a s δ : ℝ} {p : M} {y : Fin 2 → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K 0 δ 1 p y)
    (hK : IsEvolvingHeatKernel S.base.metric a 0 K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a 0)
    (hflow : Ioo a 0 ⊆ J.regular) (hcarrier : Icc a 0 ⊆ J.carrier)
    (ha : a ≤ splittingStart 0 δ 1) (hδ : 0 < δ) (hsmall : δ ≤ 1 / 128)
    (hs : s ∈ Icc (-2 : ℝ) (-1)) (q : M)
    (hR : ∀ x, (-1 : ℝ) ≤ metricScalarAt (S.base.metric s) x)
    (hN : -Y ≤ pointedNashEntropy S.base.metric K s 0 p)
    (hD : (riemannianEDistOf (S.base.metric 0) p q).toReal ≤ D)
    (hu : ∀ j, IsHeatSolution S.base.metric s 0 (y j s) (y j))
    (hterminal : ∀ j, |y j 0 q| ≤ 1 / 2)
    (hsmallMoment : finalPoleL2TransferConstant Y D * Real.sqrt (9 * Real.sqrt (18 * δ)) ≤ 1 / 16)
    (χ : M → ℝ) (hχ : Continuous χ) (hχrange : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (hdefect : (∫ x, 1 - χ x ∂conjugateKernelMeasure S.base.metric K 0 p s) ≤
      1 / (16 * finalPoleL2TransferConstant Y D ^ 2)) :
    ∃ z : M, 0 < χ z ∧
      (∫ w, (riemannianEDistOf (S.base.metric s) z w).toReal ^ 2
        ∂conjugateKernelMeasure S.base.metric K 0 q s) + ∑ j : Fin 2, y j s z ^ 2 ≤
          4 * (2 * Hn 4 + 9) := by
  classical
  let g := S.base.metric
  let μ := conjugateKernelMeasure g K 0 q s
  let ν := conjugateKernelMeasure g K 0 p s
  let C := finalPoleL2TransferConstant Y D
  let e := C * Real.sqrt (9 * Real.sqrt (18 * δ))
  have hC : 0 < C := finalPoleL2TransferConstant_pos Y D
  have he : 0 ≤ e := mul_nonneg hC.le (Real.sqrt_nonneg _)
  have hs0 : s < 0 := by linarith only [hs.2]
  have hinv : 2 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ]
    linarith only [hsmall]
  have hsband : s ∈ Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) := by
    simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub]
    constructor <;> linarith only [hs.1, hs.2, hinv, hsmall]
  have has : a ≤ s := ha.trans hsband.1
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let _ : IsProbabilityMeasure μ := hK.isProbabilityMeasure_conjugate has hs0.le le_rfl q
  let _ : IsProbabilityMeasure ν := hK.isProbabilityMeasure_conjugate has hs0.le le_rfl p
  have hχμ : Integrable χ μ :=
    hχ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hχν : Integrable χ ν :=
    hχ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hψ0 (x : M) : 0 ≤ 1 - χ x := sub_nonneg.mpr (hχrange x).2
  have hψ1 (x : M) : 1 - χ x ≤ 1 := by linarith only [(hχrange x).1]
  have hψν : Integrable (fun x => 1 - χ x) ν := (integrable_const _).sub hχν
  have hψ2ν : Integrable (fun x => (1 - χ x) ^ 2) ν :=
    ((continuous_const.sub hχ).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hE : (∫ x, (1 - χ x) ^ 2 ∂ν) ≤ 1 / (16 * C ^ 2) :=
    (integral_mono hψ2ν hψν (fun x => by
      nlinarith only [mul_nonneg (hψ0 x) (sub_nonneg.mpr (hψ1 x))])).trans hdefect
  have htransfer := integral_abs_le_final_pole_l2 hdim Y D S hS hK hg hflow hcarrier
    has hs p q hR hN hD (fun x => 1 - χ x) (continuous_const.sub hχ)
  simp only [abs_of_nonneg (hψ0 _)] at htransfer
  have hEsq : 0 ≤ ∫ x, (1 - χ x) ^ 2 ∂ν := integral_nonneg (fun _ => sq_nonneg _)
  have hCE : C ^ 2 * (∫ x, (1 - χ x) ^ 2 ∂ν) ≤ 1 / 16 := by
    have hh := mul_le_mul_of_nonneg_left hE (sq_nonneg C)
    have hid : C ^ 2 * (1 / (16 * C ^ 2)) = 1 / 16 := by field_simp [hC.ne']
    rwa [hid] at hh
  have hroot : C * Real.sqrt (∫ x, (1 - χ x) ^ 2 ∂ν) ≤ 1 / 4 := by
    have hid : (C * Real.sqrt (∫ x, (1 - χ x) ^ 2 ∂ν)) ^ 2 =
        C ^ 2 * (∫ x, (1 - χ x) ^ 2 ∂ν) := by rw [mul_pow, Real.sq_sqrt hEsq]
    nlinarith only [hCE, hid, mul_nonneg hC.le (Real.sqrt_nonneg (∫ x, (1 - χ x) ^ 2 ∂ν))]
  have hχmass : (3 / 4 : ℝ) ≤ ∫ x, χ x ∂μ := by
    have hh := htransfer.trans hroot
    rw [integral_sub (integrable_const _) hχμ] at hh
    simp only [integral_const, probReal_univ, one_smul] at hh
    linarith only [hh]
  have hycont (j : Fin 2) : Continuous (y j s) :=
    (splitting_component_contMDiff (hy.smooth j) hsband).continuous
  have hyint (j : Fin 2) : Integrable (fun x => y j s x ^ 2) μ :=
    ((hycont j).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcoord (j : Fin 2) : (∫ x, y j s x ^ 2 ∂μ) ≤ 9 / 2 := by
    have hh := hy.caloric_second_moment_le_at_final_pole hdim Y D hS hK hg hflow hcarrier
      ha hδ hsmall hs q hR hN hD j (hu j)
    have hlast : y j 0 q ^ 2 ≤ 1 / 4 := by
      have hh' := (sq_le_sq₀ (abs_nonneg (y j 0 q)) (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr
        (hterminal j)
      simpa only [sq_abs, show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num] using hh'
    change (∫ x, y j s x ^ 2 ∂μ) ≤ 2 * (0 - s) * (1 + e) + y j 0 q ^ 2 at hh
    have hsmallE : e ≤ 1 / 16 := hsmallMoment
    have hsum : 1 + e ≤ 1 + (1 / 16 : ℝ) := by linarith only [hsmallE]
    have hprod := mul_le_mul_of_nonneg_left hsum
      (by linarith only [hs.2] : 0 ≤ 2 * (0 - s))
    have hprod' := mul_le_mul_of_nonneg_right
      (by linarith only [hs.1] : 2 * (0 - s) ≤ 4) (by norm_num : (0 : ℝ) ≤ 1 + 1 / 16)
    linarith only [hh, hlast, hprod, hprod']
  have hSR : ∀ t ∈ Ioo a 0, ∀ (x : M) (V : TangentSpace I x),
      -2 * ricciTensor (g t) x V V ≤ deriv (fun r => (g r).inner x V V) t := by
    intro t ht x V
    have hh := (metricDerivAt S hS ⟨t, hflow ht⟩ x V V).deriv
    simpa only [SolutionOn.family, SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor] using hh.symm.le
  let : PseudoMetricSpace M := (g s).toPseudoMetricSpace
  let : MetricSpace M := MetricSpace.ofT0PseudoMetricSpace M
  have hpair : Integrable (fun x : M × M => dist x.1 x.2 ^ 2) (μ.prod μ) :=
    ((continuous_fst.dist continuous_snd).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let V := fun z => ∫ w, dist z w ^ 2 ∂μ
  have hVi : Integrable V μ := hpair.integral_prod_left
  have hV : (∫ z, V z ∂μ) ≤ 2 * Hn 4 := by
    have hh := hK.metricVariance_bound hg hSR has hs0.le le_rfl q q
    have hid := riemannianMetricVariance_toReal_eq_integral_prod_sq (g s)
      (conjugateKernelProbability g K hK has hs0.le le_rfl q)
      (conjugateKernelProbability g K hK has hs0.le le_rfl q)
    simp only [coe_conjugateKernelProbability] at hid
    rw [hid] at hh
    change (∫ x : M × M, dist x.1 x.2 ^ 2 ∂μ.prod μ) ≤ _ at hh
    rw [integral_prod _ hpair] at hh
    have hh' : (∫ z, V z ∂μ) ≤ Hn 4 * (0 - s) := by
      simpa only [riemannianEDistOf_self, ENNReal.toReal_zero, zero_pow (by decide : 2 ≠ 0),
        zero_add, hdim, Hn] using hh
    exact hh'.trans (by nlinarith only [hs.1, Hn_pos 4])
  let Z := fun z => V z + ∑ j : Fin 2, y j s z ^ 2
  have hZi : Integrable Z μ := by
    have hh := hVi.add ((hyint 0).add (hyint 1))
    change Integrable (fun z => V z + (y 0 s z ^ 2 + y 1 s z ^ 2)) μ at hh
    simpa only [Z, Fin.sum_univ_two] using hh
  have hZ0 (z : M) : 0 ≤ Z z := by
    dsimp only [Z, V]
    exact add_nonneg (integral_nonneg (fun _ => sq_nonneg _))
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hZmean : (∫ z, Z z ∂μ) ≤ 2 * Hn 4 + 9 := by
    have hvint := integral_add hVi ((hyint 0).add (hyint 1))
    have hsint := integral_add (hyint 0) (hyint 1)
    simp only [Pi.add_apply] at hvint hsint
    rw [hsint] at hvint
    simp only [Z, Fin.sum_univ_two]
    rw [hvint]
    linarith only [hV, hcoord 0, hcoord 1]
  have hbudget : 0 < 2 * Hn 4 + 9 := by have hh := Hn_pos 4; positivity
  have hχB : Integrable (fun z => 4 * (2 * Hn 4 + 9) * χ z) μ := hχμ.const_mul _
  have hex : ∃ z, 0 < χ z ∧ Z z ≤ 4 * (2 * Hn 4 + 9) := by
    by_contra! hnot
    have hpoint (z : M) : 0 ≤ Z z - 4 * (2 * Hn 4 + 9) * χ z := by
      by_cases hz : 0 < χ z
      · have hh := hnot z hz
        have hχle := mul_le_mul_of_nonneg_left (hχrange z).2
          (by positivity : 0 ≤ 4 * (2 * Hn 4 + 9))
        nlinarith only [hh, hχle]
      · have hzero : χ z = 0 := le_antisymm (le_of_not_gt hz) (hχrange z).1
        simpa only [hzero, mul_zero, sub_zero] using hZ0 z
    have hh : 0 ≤ ∫ z, Z z - 4 * (2 * Hn 4 + 9) * χ z ∂μ :=
      MeasureTheory.integral_nonneg hpoint
    rw [integral_sub hZi hχB, integral_const_mul] at hh
    nlinarith only [hh, hZmean, hχmass, hbudget]
  obtain ⟨z, hzχ, hzZ⟩ := hex
  exact ⟨z, hzχ, hzZ⟩
end RicciFlow.Bamler.Structure
