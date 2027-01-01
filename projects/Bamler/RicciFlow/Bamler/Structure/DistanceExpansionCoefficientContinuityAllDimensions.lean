/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.DistanceExpansionCoefficientContinuity
import RicciFlow.Bamler.Structure.ComparisonCoefficientContinuityAllDimensions

/-! # Continuity and compact bounds for the actual distance coefficients in every dimension -/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology NNReal
namespace RicciFlow.Bamler.Structure

private theorem continuous_short_family {X : Type*} [TopologicalSpace X]
    (n : ℕ) {Y η A : X → ℝ} {D L : X → NNReal}
    (hY : Continuous Y) (hη : Continuous η) (hA : Continuous A)
    (hD : Continuous (fun x => (D x : ℝ))) (hL : Continuous (fun x => (L x : ℝ)))
    (hη0 : ∀ x, 0 < η x) (hA0 : ∀ x, 0 < A x) :
    Continuous (fun x => shortDistanceExpansionBound n (Y x) (η x) (A x) (D x) (L x)) := by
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
  have hc := continuous_kernelPowerComparisonConstant_all_dimensions n hl hη.neg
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
  have hk := (RicciFlow.Bamler.HeatKernelBootstrap.continuousOn_kernelBound_all_dimensions
    n).comp_continuous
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
  have hden : Continuous (fun x => shortHeatOverlapLower n (Y x) (η x) (A x) (D x) (L x) /
      (2 * selfsimilarHeatTestConstant n (A x) (weightedPotentialLowerConstant n (Y x + 1)))) :=
    ho.div (continuous_const.mul hC) (fun x =>
      mul_ne_zero (by norm_num) (selfsimilarHeatTestConstant_pos n (hA0 x)).ne')
  unfold shortDistanceExpansionBound
  exact (continuous_const.mul (continuous_const.mul hτ).sqrt).add
    (((((continuous_const.mul hV).mul (continuous_const.mul hτ)).add
      ((continuous_const.mul hU).mul (continuous_const.mul hτ))).div hden (fun x =>
        (div_pos (shortHeatOverlapLower_pos n _ _ _ _ _)
          (mul_pos (by norm_num) (selfsimilarHeatTestConstant_pos n (hA0 x)))).ne')).sqrt)

/-- The unchanged quarter-scale distance coefficient varies jointly on positive beta. -/
theorem continuousOn_distanceExpansionShortBound_all_dimensions (n : ℕ) :
    ContinuousOn (fun z : ℝ × ℝ × ℝ => distanceExpansionShortBound n z.1 z.2.1 z.2.2)
      {z | 0 < z.2.2} := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  let X := {z : ℝ × ℝ × ℝ // 0 < z.2.2}
  have hY : Continuous (fun z : X => z.1.1) := by fun_prop
  have hD : Continuous (fun z : X => z.1.2.1) := by fun_prop
  have hβ : Continuous (fun z : X => z.1.2.2) := by fun_prop
  have hi := hβ.inv₀ (fun z => z.2.ne')
  have hL : Continuous (fun z : X => (distanceExpansionTerminalBudget z.1.2.2 : ℝ)) := by
    change Continuous (fun z : X => 8 * z.1.2.2⁻¹ ^ 2)
    exact continuous_const.mul (hi.pow 2)
  have htransport : Continuous (fun z : X =>
      (distanceExpansionTransportBudget z.1.2.1 z.1.2.2 : ℝ)) :=
    (continuous_const.mul hD.abs).div hβ.sqrt (fun z => (Real.sqrt_pos.mpr z.2).ne')
  exact continuous_short_family n hY (hβ.div_const 4) (hL.add continuous_const)
    htransport hL (fun z => div_pos z.2 (by norm_num))
      (fun z => by have h := (distanceExpansionTerminalBudget z.1.2.2).coe_nonneg; positivity)

/-- Each fixed number of updates preserves joint continuity of the actual coefficient. -/
theorem continuousOn_distanceExpansionIteratedBound_all_dimensions (n : ℕ) (k : ℕ) :
    ContinuousOn
      (fun z : ℝ × ℝ × ℝ => distanceExpansionIteratedBound n z.1 z.2.1 z.2.2 k)
      {z | 0 < z.2.2} := by
  induction k with
  | zero =>
    simp only [distanceExpansionIteratedBound]
    fun_prop
  | succ k ih =>
    exact (continuousOn_distanceExpansionShortBound_all_dimensions n).comp
      (continuous_fst.continuousOn.prodMk (ih.prodMk (continuous_snd.snd.continuousOn)))
      (fun z hz => hz)

private theorem compact_finite_iterates (n : ℕ)
    {B : Set (ℝ × ℝ × ℝ)} (hB : IsCompact B) (hpos : B ⊆ {z | 0 < z.2.2}) (N : ℕ) :
    ∃ C > 0, ∀ k ≤ N, ∀ z ∈ B, distanceExpansionIteratedBound n z.1 z.2.1 z.2.2 k ≤ C := by
  have bound (k : ℕ) : ∃ C > 0, ∀ z ∈ B,
      distanceExpansionIteratedBound n z.1 z.2.1 z.2.2 k ≤ C := by
    obtain ⟨a, ha⟩ := hB.bddAbove_image
      ((continuousOn_distanceExpansionIteratedBound_all_dimensions n k).mono hpos)
    exact ⟨max 1 a, zero_lt_one.trans_le (le_max_left _ _),
      fun z hz => (ha ⟨z, hz, rfl⟩).trans (le_max_right _ _)⟩
  induction N with
  | zero =>
    obtain ⟨C, hC, hu⟩ := bound 0
    exact ⟨C, hC, fun k hk => by simpa only [Nat.le_zero.mp hk] using hu⟩
  | succ N ih =>
    obtain ⟨C, hC, hu⟩ := ih
    obtain ⟨A, _, hv⟩ := bound (N + 1)
    refine ⟨max C A, hC.trans_le (le_max_left _ _), ?_⟩
    intro k hk z hz
    rcases Nat.le_or_eq_of_le_succ hk with hk | rfl
    · exact (hu k hk z hz).trans (le_max_left _ _)
    · exact (hv z hz).trans (le_max_right _ _)

/-- Compact positive-beta budgets bound every possible finite iteration count. -/
theorem exists_uniform_distanceExpansionBound_on_isCompact_all_dimensions (n : ℕ)
    {B : Set (ℝ × ℝ × ℝ)} (hB : IsCompact B) (hpos : B ⊆ {z | 0 < z.2.2}) :
    ∃ C > 0, ∀ z ∈ B, distanceExpansionBound n z.1 z.2.1 z.2.2 ≤ C := by
  have hi : ContinuousOn (fun z : ℝ × ℝ × ℝ => z.2.2⁻¹) B :=
    continuous_snd.snd.continuousOn.inv₀ (fun z hz => (hpos hz).ne')
  have hc : ContinuousOn (fun z : ℝ × ℝ × ℝ => 2 * z.2.2⁻¹ ^ 2) B :=
    continuousOn_const.mul (hi.pow 2)
  obtain ⟨a, ha⟩ := hB.bddAbove_image hc
  obtain ⟨C, hC, hu⟩ := compact_finite_iterates n hB hpos (⌈a⌉₊ + 1)
  refine ⟨C, hC, ?_⟩
  intro z hz
  have hcount : distanceExpansionStepCount z.2.2 ≤ ⌈a⌉₊ + 1 :=
    Nat.add_le_add_right (Nat.ceil_mono (ha ⟨z, hz, rfl⟩)) 1
  exact max_le (hu 0 (Nat.zero_le _) z hz) (hu _ hcount z hz)

end RicciFlow.Bamler.Structure
