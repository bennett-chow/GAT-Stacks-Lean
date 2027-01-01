/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ContinuousDistanceExpansionChoices
import RicciFlow.Bamler.Structure.CrossPoleTransferConstants
import RicciFlow.Bamler.Structure.PotentialDifferenceHessianParameters
import Mathlib.Topology.Order.Compact

/-! # Continuous transfer majorants and potential-difference error cutoffs -/

set_option autoImplicit false
noncomputable section
open Set
open scoped Topology
namespace RicciFlow.Bamler.Structure

/-- A continuous large coefficient dominates the actual cross-pole transfer bound. -/
theorem exists_continuous_crossPoleTransferBound_majorant {n : ℕ} (hn : 0 < n) :
    ∃ C : C({z : ℝ × ℝ × ℝ × ℝ // 0 < z.2.2.1 ∧ 0 < z.2.2.2}, ℝ),
      ∀ z, 1 < C z ∧
        crossPoleTransferBound n z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2 ≤ C z := by
  let X := {z : ℝ × ℝ × ℝ × ℝ // 0 < z.2.2.1 ∧ 0 < z.2.2.2}
  obtain ⟨Cd, _, hCd⟩ := exists_continuous_distanceExpansion_choices hn
  let σ := fun z : X => crossPoleTransferCutoff n z.1.2.2.1 z.1.2.2.2
  have hσ : Continuous σ := by
    dsimp only [σ, crossPoleTransferCutoff]
    fun_prop
  have hσpos (z : X) : 0 < σ z :=
    (crossPoleTransferCutoff_pos_le n z.2.1 z.2.2).1
  let P := fun z : X => (⟨(z.1.1, z.1.2.1, σ z), hσpos z⟩ :
    {w : ℝ × ℝ × ℝ // 0 < w.2.2})
  have hP : Continuous P := by fun_prop
  let d := fun z : X => Cd (P z)
  have hd : Continuous d := Cd.continuous.comp hP
  have hdpos (z : X) : 0 < d z := (hCd (P z)).1
  have hdbound (z : X) : distanceExpansionBound n z.1.1 z.1.2.1 (σ z) ≤ d z :=
    (hCd (P z)).2.2.1
  have hβ : Continuous (fun z : X => z.1.2.2.1) := by fun_prop
  have hθ : Continuous (fun z : X => z.1.2.2.2) := by fun_prop
  let L0 := fun z : X => (crossPoleTransferLateBudget z.1.2.2.1 z.1.2.2.2 : ℝ)
  let L1 := fun z : X => (crossPoleTransferEarlyBudget n z.1.2.2.1 z.1.2.2.2 : ℝ)
  have hL0 : Continuous L0 :=
    (continuous_const.mul ((hβ.inv₀ (fun z => z.2.1.ne')).abs.add continuous_const)).div
      hθ.abs (fun z => abs_ne_zero.mpr z.2.2.ne')
  have hL1 : Continuous L1 :=
    (continuous_const.mul hσ).div hθ.abs (fun z => abs_ne_zero.mpr z.2.2.ne')
  let F := fun (z : X) (s : ℝ) => weightedKernelComparisonConstant n
    (crossPoleTransferExponent n) 0 (-1) z.1.1
    (s * 2 * d z / Real.sqrt z.1.2.2.2) (L0 z) (L1 z)
  have htransport : Continuous (fun z : X × ℝ =>
      z.2 * 2 * d z.1 / Real.sqrt z.1.1.2.2.2) :=
    ((continuous_snd.mul continuous_const).mul (hd.comp continuous_fst)).div
      (hθ.comp continuous_fst).sqrt (fun z => (Real.sqrt_pos.mpr z.1.2.2).ne')
  have hY : Continuous (fun z : X => z.1.1) := by fun_prop
  have hF := continuous_weightedKernelComparisonConstant (X := X × ℝ) hn
    (α₀ := fun _ => crossPoleTransferExponent n) (α₁ := fun _ => 0)
    (R := fun _ => -1) (Y := fun z => z.1.1.1)
    (D := fun z => z.2 * 2 * d z.1 / Real.sqrt z.1.1.2.2.2)
    (L0 := fun z => L0 z.1) (L1 := fun z => L1 z.1)
    continuous_const continuous_const continuous_const (hY.comp continuous_fst)
    htransport (hL0.comp continuous_fst) (hL1.comp continuous_fst)
    (fun _ => (crossPoleTransferExponent_spec n).1.1)
    (fun _ => (crossPoleTransferExponent_spec n).1.2)
    (fun z => (crossPoleTransferLateBudget z.1.1.2.2.1 z.1.1.2.2.2).coe_nonneg)
    (fun z => (crossPoleTransferEarlyBudget n z.1.1.2.2.1 z.1.1.2.2.2).coe_nonneg)
  change Continuous (Function.uncurry F) at hF
  have hsup := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).continuous_sSup (f := F) hF
  refine ⟨⟨fun z => 1 + sSup (F z '' Icc (0 : ℝ) 1), continuous_const.add hsup⟩,
    fun z => ?_⟩
  have hslice := hF.comp (Continuous.prodMk_right (Y := ℝ) z)
  change Continuous (F z) at hslice
  have hbdd := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).bddAbove_image
    hslice.continuousOn
  have hzero : F z 0 ≤ sSup (F z '' Icc (0 : ℝ) 1) :=
    le_csSup hbdd (mem_image_of_mem (F z) (by norm_num : (0 : ℝ) ∈ Icc 0 1))
  have hFpos : 0 < F z 0 := weightedKernelComparisonConstant_pos n
    (crossPoleTransferExponent n) 0 (-1) z.1.1
    (0 * 2 * d z / Real.sqrt z.1.2.2.2) (L0 z) (L1 z)
  have hpositive : 0 < sSup (F z '' Icc (0 : ℝ) 1) := hFpos.trans_le hzero
  constructor
  · change 1 < 1 + sSup (F z '' Icc (0 : ℝ) 1)
    exact lt_add_of_pos_right _ hpositive
  · let a := distanceExpansionBound n z.1.1 z.1.2.1 (σ z)
    let s := a / d z
    have hs : s ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (distanceExpansionBound_pos _ _ _ _).le (hdpos z).le,
        (div_le_one (hdpos z)).mpr (hdbound z)⟩
    have he : s * 2 * d z / Real.sqrt z.1.2.2.2 =
        (crossPoleTransferTransportBudget n z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2 : ℝ) := by
      change (a / d z) * 2 * d z / Real.sqrt z.1.2.2.2 =
        2 * a / Real.sqrt |z.1.2.2.2|
      rw [abs_of_pos z.2.2]
      rw [mul_right_comm (a / d z) 2 (d z), div_mul_cancel₀ a (hdpos z).ne',
        mul_comm a (2 : ℝ)]
    have heq : crossPoleTransferBound n z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2 = F z s := by
      dsimp only [F]
      rw [he]
      rfl
    change crossPoleTransferBound n z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2 ≤
      1 + sSup (F z '' Icc (0 : ℝ) 1)
    rw [heq]
    exact (le_csSup hbdd (mem_image_of_mem (F z) hs)).trans
      (le_add_of_nonneg_left zero_le_one)

/-- A continuous positive cutoff controls both actual numerical error functions. -/
theorem exists_continuous_potentialDifference_error_cutoff {n : ℕ} (hn : 0 < n) :
    ∃ δ₀ : C({z : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ //
      0 < z.2.2.1 ∧ 0 < z.2.2.2.1 ∧ 0 < z.2.2.2.2.2}, ℝ),
      ∀ z, let Y := z.1.1
        let D := z.1.2.1
        let β := z.1.2.2.1
        let θ := z.1.2.2.2.1
        let L := z.1.2.2.2.2.1
        let ρ := z.1.2.2.2.2.2
        0 < δ₀ z ∧ δ₀ z < 1 ∧
          ∀ δ : ℝ, δ ≤ δ₀ z → θ ≤ L →
            potentialDifferenceHessianError n Y D β θ L δ ≤ ρ / 2 ∧
              potentialDifferenceHeatError n Y D β θ L δ ≤ ρ := by
  let X := {z : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ //
    0 < z.2.2.1 ∧ 0 < z.2.2.2.1 ∧ 0 < z.2.2.2.2.2}
  obtain ⟨C, hC⟩ := exists_continuous_crossPoleTransferBound_majorant hn
  let Y := fun z : X => z.1.1
  let D := fun z : X => z.1.2.1
  let β := fun z : X => z.1.2.2.1
  let θ := fun z : X => z.1.2.2.2.1
  let L := fun z : X => z.1.2.2.2.2.1
  let ρ := fun z : X => z.1.2.2.2.2.2
  have hY : Continuous Y := by fun_prop
  have hβ : Continuous β := by fun_prop
  have hθ : Continuous θ := by fun_prop
  have hL : Continuous L := by fun_prop
  have hρ : Continuous ρ := by fun_prop
  have hi := hβ.inv₀ (fun z => z.2.1.ne')
  let P := fun z : X => (⟨(Y z + 1, D z, β z, θ z), z.2.1, z.2.2.1⟩ :
    {w : ℝ × ℝ × ℝ × ℝ // 0 < w.2.2.1 ∧ 0 < w.2.2.2})
  have hP : Continuous P := by fun_prop
  have hCP : Continuous (fun z : X => C (P z)) := C.continuous.comp hP
  let η := fun z : X => twoPoleInnerBand (θ z) (L z) (β z)⁻¹
  have hηpos (z : X) : 0 < η z := (twoPoleInnerBand_spec z.2.2.1 _ _).1.1
  have hη : Continuous η :=
    (hθ.div_const 2).inf (continuous_const.div
      ((continuous_const.add hL.abs).add hi.abs) (fun z => by positivity))
  have hW : Continuous (fun z : X => weightedSolitonTimeConstant n (Y z + 1)) := by
    unfold weightedSolitonTimeConstant improvedL2TimeConstant weightedCurvatureTimeConstant
      weightedEnergySourceConstant weightedEnergyBoundaryConstant weightedPotentialLowerConstant
    fun_prop
  have hQ : Continuous (fun z : X => selfsimilarWeightedTensorBound n (Y z) (η z)) :=
    hW.mul (((hη.pow 2).div_const 2).log
      (fun z => (div_pos (sq_pos_of_pos (hηpos z)) (by norm_num)).ne')).abs
  have hB : Continuous (fun z : X => weightedBracketScalarTimeConstant n (Y z + 1)) := by
    unfold weightedBracketScalarTimeConstant weightedCurvatureTimeConstant
      weightedEnergySourceConstant weightedEnergyBoundaryConstant weightedPotentialLowerConstant
    fun_prop
  have hR : Continuous (fun z : X => Real.sqrt
      (weightedBracketScalarTimeConstant n (Y z + 1) + Y z * Real.exp (11 * (n : ℝ)))) :=
    (hB.add (hY.mul continuous_const)).sqrt
  let MH := fun z : X => 4 * (C (P z) * (L z + (β z)⁻¹) + L z) *
    (selfsimilarWeightedTensorBound n (Y z) (η z) + 1)
  let MR := fun z : X => (C (P z) + 1) * (L z - θ z) * Real.sqrt
    (weightedBracketScalarTimeConstant n (Y z + 1) + Y z * Real.exp (11 * (n : ℝ)))
  have hMH : Continuous MH :=
    (continuous_const.mul ((hCP.mul (hL.add hi)).add hL)).mul (hQ.add continuous_const)
  have hMR : Continuous MR := ((hCP.add continuous_const).mul (hL.sub hθ)).mul hR
  let δ₀ := fun z : X => min (1 / 2)
    (min ((ρ z / (2 * (1 + |MH z|))) ^ 2) ((ρ z / (1 + |MR z|)) ^ 2))
  have hc : Continuous δ₀ := continuous_const.inf
    ((hρ.div (continuous_const.mul (continuous_const.add hMH.abs))
      (fun z => ne_of_gt (show 0 < 2 * (1 + |MH z|) by positivity))).pow 2 |>.inf
        ((hρ.div (continuous_const.add hMR.abs)
          (fun z => ne_of_gt (show 0 < 1 + |MR z| by positivity))).pow 2))
  refine ⟨⟨δ₀, hc⟩, fun z => ?_⟩
  have hρpos : 0 < ρ z := z.2.2.2
  have hδpos : 0 < δ₀ z := by dsimp only [δ₀]; positivity
  refine ⟨hδpos, (min_le_left _ _).trans_lt (by norm_num : (1 / 2 : ℝ) < 1), ?_⟩
  intro δ hδ hθL
  have hβpos : 0 < β z := z.2.1
  have hθpos : 0 < θ z := z.2.2.1
  have hLpos : 0 < L z := hθpos.trans_le hθL
  have hroot : 0 ≤ Real.sqrt δ := Real.sqrt_nonneg _
  have hten : 0 ≤ selfsimilarWeightedTensorBound n (Y z) (η z) + 1 :=
    add_nonneg (selfsimilarWeightedTensorBound_nonneg _ _ _) zero_le_one
  have hcoeff := (hC (P z)).2
  have hHfactor :
      4 * (crossPoleTransferBound n (Y z + 1) (D z) (β z) (θ z) *
        (L z + (β z)⁻¹) + L z) ≤ 4 * (C (P z) * (L z + (β z)⁻¹) + L z) :=
    mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_right hcoeff
        (add_nonneg hLpos.le (inv_pos.mpr hβpos).le)) le_rfl) (by norm_num)
  have hH : potentialDifferenceHessianError n (Y z) (D z) (β z) (θ z) (L z) δ ≤
      MH z * Real.sqrt δ := by
    change (4 * (crossPoleTransferBound n (Y z + 1) (D z) (β z) (θ z) *
      (L z + (β z)⁻¹) + L z)) *
      (Real.sqrt δ * (selfsimilarWeightedTensorBound n (Y z) (η z) + 1)) ≤ _
    calc
      _ ≤ (4 * (C (P z) * (L z + (β z)⁻¹) + L z)) *
          (Real.sqrt δ * (selfsimilarWeightedTensorBound n (Y z) (η z) + 1)) :=
        mul_le_mul_of_nonneg_right hHfactor (mul_nonneg hroot hten)
      _ = MH z * Real.sqrt δ := by dsimp only [MH]; ring
  have hRfactor : (crossPoleTransferBound n (Y z + 1) (D z) (β z) (θ z) + 1) *
      (L z - θ z) ≤ (C (P z) + 1) * (L z - θ z) :=
    mul_le_mul_of_nonneg_right (add_le_add hcoeff (le_refl 1)) (sub_nonneg.mpr hθL)
  have hRbound : potentialDifferenceHeatError n (Y z) (D z) (β z) (θ z) (L z) δ ≤
      MR z * Real.sqrt δ := by
    change ((crossPoleTransferBound n (Y z + 1) (D z) (β z) (θ z) + 1) *
      (L z - θ z)) * (Real.sqrt δ * Real.sqrt
        (weightedBracketScalarTimeConstant n (Y z + 1) + Y z * Real.exp (11 * (n : ℝ)))) ≤ _
    calc
      _ ≤ ((C (P z) + 1) * (L z - θ z)) * (Real.sqrt δ * Real.sqrt
          (weightedBracketScalarTimeConstant n (Y z + 1) + Y z * Real.exp (11 * (n : ℝ)))) :=
        mul_le_mul_of_nonneg_right hRfactor (mul_nonneg hroot (Real.sqrt_nonneg _))
      _ = MR z * Real.sqrt δ := by dsimp only [MR]; ring
  have hbound (A R : ℝ) (hRpos : 0 < R) (hh : δ ≤ (R / (1 + |A|)) ^ 2) :
      A * Real.sqrt δ ≤ R := by
    have hden : 0 < 1 + |A| := by positivity
    have hs := Real.sqrt_le_sqrt hh
    rw [Real.sqrt_sq (div_pos hRpos hden).le] at hs
    have hA : A ≤ 1 + |A| := (le_abs_self A).trans (le_add_of_nonneg_left zero_le_one)
    exact (mul_le_mul_of_nonneg_right hA hroot).trans
      (by simpa only [mul_comm] using (le_div_iff₀ hden).mp hs)
  have hδH : δ ≤ ((ρ z / 2) / (1 + |MH z|)) ^ 2 := by
    rw [div_div]
    exact hδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδR : δ ≤ (ρ z / (1 + |MR z|)) ^ 2 :=
    hδ.trans ((min_le_right _ _).trans (min_le_right _ _))
  exact ⟨hH.trans (hbound _ _ (half_pos hρpos) hδH),
    hRbound.trans (hbound _ _ hρpos hδR)⟩

end RicciFlow.Bamler.Structure
