/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.InitialCommonSublevel
import RicciFlow.Bamler.Structure.DistanceExpansionCoefficientContinuity
/-! # Continuous and locally uniform common-sublevel constants

The explicit constants in the Section9 common-sublevel Claim of Bamler III
(arXiv2009.03243v2, source2766–2768) are jointly continuous in Y, D and beta>0.
On compact parameter sets a positive upper potential bound and positive lower
volume coefficient may be chosen before radius or flow geometry. Dimension0
uses the actual constants0 and1. No flow existence is needed for this choice.
-/

set_option autoImplicit false
noncomputable section
open Set
open RicciFlow.Bamler.HeatKernelBootstrap
open DifferentialGeometry.PDE.RicciFlow.Entropy
namespace RicciFlow.Bamler.Structure
private theorem continuous_common_family {X : Type*} [TopologicalSpace X]
    {n : ℕ} (hn : 0 < n) {Y η A : X → ℝ} {D L : X → NNReal}
    (hY : Continuous Y) (hη : Continuous η) (hA : Continuous A)
    (hD : Continuous (fun x => (D x : ℝ))) (hL : Continuous (fun x => (L x : ℝ)))
    (hη0 : ∀ x, 0 < η x) (hA0 : ∀ x, 0 < A x) :
    Continuous (fun x => shortHeatOverlapLower n (Y x) (η x) (A x) (D x) (L x) /
      selfsimilarHeatTestConstant n (A x) (weightedPotentialLowerConstant n (Y x + 1))) ∧
    Continuous (fun x => shortHeatFirstKernelCoefficient n (Y x) (η x) (L x)) ∧
    Continuous (fun x => shortHeatSecondKernelCoefficient n (Y x) (η x) (D x) (L x)) := by
  have hp : Continuous (fun x => (kernelProfileLipschitz n 1 (-η x) : ℝ)) := by
    change Continuous (fun x =>
      (2 / Real.sqrt 1 + Real.sqrt ((n : ℝ) / (2 * 1) - -η x)) / 2)
    fun_prop
  have hl : Continuous (fun x => kernelPowerSmallExponent n (-η x) (L x)) := by
    unfold kernelPowerSmallExponent
    exact (continuous_const.add ((continuous_const.mul (hp.pow 2)).mul hL)).inv₀
      (fun x => by
        change 2 + 32 * (kernelProfileLipschitz n 1 (-η x) : ℝ) ^ 2 * (L x : ℝ) ≠ 0
        positivity)
  have hl0 (x : X) := (kernelPowerSmallExponent_mem n (-η x) (L x)).1
  have hl1 (x : X) := (kernelPowerSmallExponent_mem n (-η x) (L x)).2
  have hc := continuous_kernelPowerComparisonConstant hn hl hη.neg
    (hY.add (continuous_const (y := (1 : ℝ)))) hD hL hL hl0 hl1
  have hcLog := hc.log (fun x =>
    (kernelPowerComparisonConstant_pos n _ _ _ _ _ _).ne')
  have hAlog := hA.log (fun x => (hA0 x).ne')
  have hlinv := hl.inv₀ (fun x => (hl0 x).ne')
  have ho : Continuous (fun x => shortHeatOverlapLower n (Y x) (η x) (A x) (D x) (L x)) := by
    unfold shortHeatOverlapLower uniformHeatOverlapLower
    exact (((continuous_const.sub hcLog).div hl (fun x => (hl0 x).ne')).add
      (((continuous_const.mul (continuous_const.sub hlinv)).mul hAlog))).sub
        (hA.mul hY.abs) |>.sub ((hA.add hlinv |>.sub continuous_const).mul continuous_const)
          |>.rexp
  have hB : Continuous (fun x => weightedPotentialLowerConstant n (Y x + 1)) := by
    unfold weightedPotentialLowerConstant
    fun_prop
  have hC : Continuous (fun x => selfsimilarHeatTestConstant n (A x)
      (weightedPotentialLowerConstant n (Y x + 1))) := by
    unfold selfsimilarHeatTestConstant
    exact (hA.rpow_const (fun x => Or.inl (hA0 x).ne')).mul
      (((hA.sub continuous_const).mul hB).rexp)
  have hτ : Continuous (fun x => η x * (1 + (L x : ℝ))) :=
    hη.mul (continuous_const.add hL)
  have hk := (RicciFlow.Bamler.HeatKernelBootstrap.continuousOn_kernelBound hn).comp_continuous
    hτ (fun x => by
      change 0 ≤ η x * (1 + (L x : ℝ))
      exact mul_nonneg (hη0 x).le (by positivity))
  have hU : Continuous (fun x => shortHeatFirstKernelCoefficient n (Y x) (η x) (L x)) :=
    hk.mul ((hY.add continuous_const).rexp)
  have hlogL := ((continuous_const (y := (1 : ℝ))).add hL).log
    (fun x => by change 1 + (L x : ℝ) ≠ 0; positivity)
  have hV : Continuous (fun x => shortHeatSecondKernelCoefficient n (Y x) (η x) (D x) (L x)) := by
    unfold shortHeatSecondKernelCoefficient RicciFlow.Bamler.Entropy.nashTransportLowerBudget
    apply hk.mul
    fun_prop
  exact ⟨ho.div hC (fun x => (selfsimilarHeatTestConstant_pos n (hA0 x)).ne'), hU, hV⟩

/-- Joint continuity of the explicit potential and volume constants in every dimension. -/
theorem continuousOn_commonPotentialSublevelConstants (n : ℕ) :
    ContinuousOn (fun z : ℝ × ℝ × ℝ =>
      (commonPotentialSublevelBound n z.1 z.2.1 z.2.2,
       commonPotentialSublevelVolumeCoefficient n z.1 z.2.1 z.2.2)) {z | 0 < z.2.2} := by
  by_cases hn : n = 0
  · simp only [commonPotentialSublevelBound, commonPotentialSublevelVolumeCoefficient,
      ite_eq_left hn]
    fun_prop
  simp only [commonPotentialSublevelBound, commonPotentialSublevelVolumeCoefficient,
    ite_eq_right hn]
  apply continuousOn_iff_continuous_domRestrict.mpr
  let X := {z : ℝ × ℝ × ℝ // 0 < z.2.2}
  have hY : Continuous (fun z : X => z.1.1) := by fun_prop
  have hD : Continuous (fun z : X => z.1.2.1) := by fun_prop
  have hβ : Continuous (fun z : X => z.1.2.2) := by fun_prop
  have hi := hβ.inv₀ (fun z => z.2.ne')
  let η : X → ℝ := fun z => z.1.2.2 / 4
  let L : X → NNReal := fun z => distanceExpansionTerminalBudget z.1.2.2
  let A : X → ℝ := fun z => (L z : ℝ) + 1
  let D' : X → NNReal := fun z => distanceExpansionTransportBudget z.1.2.1 z.1.2.2
  let C : X → ℝ := fun z =>
    selfsimilarHeatTestConstant n (A z) (weightedPotentialLowerConstant n (z.1.1 + 1))
  let c : X → ℝ := fun z => shortHeatOverlapLower n z.1.1 (η z) (A z) (D' z) (L z) / C z
  let U : X → ℝ := fun z => shortHeatFirstKernelCoefficient n z.1.1 (η z) (L z)
  let V : X → ℝ := fun z => shortHeatSecondKernelCoefficient n z.1.1 (η z) (D' z) (L z)
  have hL : Continuous (fun z : X => (L z : ℝ)) := by
    change Continuous (fun z : X => 8 * z.1.2.2⁻¹ ^ 2)
    exact continuous_const.mul (hi.pow 2)
  have htransport : Continuous (fun z : X => (D' z : ℝ)) :=
    (continuous_const.mul hD.abs).div hβ.sqrt (fun z => (Real.sqrt_pos.mpr z.2).ne')
  have hη : Continuous η := hβ.div_const 4
  have hη0 (z : X) : 0 < η z := div_pos z.2 (by norm_num)
  have hA0 (z : X) : 0 < A z := by dsimp only [A]; positivity
  obtain ⟨hc, hU, hV⟩ := continuous_common_family (Nat.pos_of_ne_zero hn) hY hη
    (hL.add continuous_const) htransport hL hη0 hA0
  have hc0 (z : X) : 0 < c z :=
    div_pos (shortHeatOverlapLower_pos n _ _ _ _ _) (selfsimilarHeatTestConstant_pos n (hA0 z))
  have hk0 (z : X) : 0 < kernelBound n (η z * (1 + (L z : ℝ))) :=
    kernelBound_pos (Nat.pos_of_ne_zero hn) (mul_nonneg (hη0 z).le (by positivity))
  have hU0 (z : X) : 0 < U z := mul_pos (hk0 z) (Real.exp_pos _)
  have hV0 (z : X) : 0 < V z := mul_pos (hk0 z) (Real.exp_pos _)
  change Continuous (fun z : X =>
    (Real.log (perelmanDensityPrefactor n 1 / (c z / 4)),
      c z * (η z) ^ ((n : ℝ) / 2) / (2 * U z * V z)))
  have hPref : 0 < perelmanDensityPrefactor n 1 := prefactor_pos n (by norm_num)
  have hb := (continuous_const.div (hc.div_const 4)
    (fun z => (div_pos (hc0 z) (by norm_num)).ne')).log
      (fun z => (div_pos hPref (div_pos (hc0 z) (by norm_num))).ne')
  have hv : Continuous (fun z : X => c z * η z ^ ((n : ℝ) / 2) / (2 * U z * V z)) :=
    (hc.mul (hη.rpow_const (fun z => Or.inl (hη0 z).ne'))).div
    ((continuous_const.mul hU).mul hV)
    (fun z => (mul_pos (mul_pos (by norm_num) (hU0 z)) (hV0 z)).ne')
  exact hb.prodMk hv

/-- Positive uniform constants on any compact subset of the beta-positive parameter domain. -/
theorem exists_uniform_commonPotentialSublevelConstants_on_isCompact (n : ℕ) {B : Set (ℝ × ℝ × ℝ)}
    (hB : IsCompact B) (hpos : B ⊆ {z | 0 < z.2.2}) :
    ∃ A > 0, ∃ c > 0, ∀ z ∈ B,
      commonPotentialSublevelBound n z.1 z.2.1 z.2.2 ≤ A ∧
      c ≤ commonPotentialSublevelVolumeCoefficient n z.1 z.2.1 z.2.2 := by
  have hc := (continuousOn_commonPotentialSublevelConstants n).mono hpos
  obtain ⟨a, ha⟩ := hB.bddAbove_image hc.fst
  obtain ⟨c, hc0, hcb⟩ := hB.exists_forall_le' hc.snd
    (fun z hz => commonPotentialSublevelVolumeCoefficient_pos n _ _ (hpos hz))
  exact ⟨max 1 a, zero_lt_one.trans_le (le_max_left _ _), c, hc0,
    fun z hz => ⟨(ha ⟨z, hz, rfl⟩).trans (le_max_right _ _), hcb z hz⟩⟩
end RicciFlow.Bamler.Structure
