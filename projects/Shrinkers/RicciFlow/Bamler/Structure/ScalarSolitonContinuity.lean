/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ScalarSolitonL1Threshold

/-! # Joint continuity and uniform smallness of the existing scalar soliton modulus -/

set_option autoImplicit false
noncomputable section
open Set
namespace RicciFlow.Bamler.Structure

/-- The actual square-error coefficient is continuous for every numerical dimension. -/
theorem continuous_scalarDefectSquareTimeConstant (n : ℕ) :
    Continuous (scalarDefectSquareTimeConstant n) := by
  have hpotential : Continuous (weightedPotentialLowerConstant n) := by
    unfold weightedPotentialLowerConstant
    fun_prop
  have hsource : Continuous (weightedEnergySourceConstant n) := by
    unfold weightedEnergySourceConstant
    fun_prop
  have hboundary : Continuous (weightedEnergyBoundaryConstant n) := by
    unfold weightedEnergyBoundaryConstant
    fun_prop
  have hcurvature : Continuous (weightedCurvatureTimeConstant n) := by
    unfold weightedCurvatureTimeConstant
    fun_prop
  unfold scalarDefectSquareTimeConstant
  fun_prop

/-- Joint continuity includes zero and all real smallness/entropy inputs. -/
theorem continuous_scalarSolitonL1Error (n : ℕ) :
    Continuous (fun z : ℝ × ℝ => scalarSolitonL1Error n z.1 z.2) := by
  have hc : Continuous (fun z : ℝ × ℝ => scalarDefectSquareTimeConstant n z.1) :=
    (continuous_scalarDefectSquareTimeConstant n).comp continuous_fst
  unfold scalarSolitonL1Error
  fun_prop

/-- The unchanged threshold is jointly continuous on the whole real plane. -/
theorem continuous_scalarSolitonL1Threshold (n : ℕ) :
    Continuous (fun z : ℝ × ℝ => scalarSolitonL1Threshold n z.1 z.2) := by
  have hc : Continuous (fun z : ℝ × ℝ => scalarDefectSquareTimeConstant n z.1) :=
    (continuous_scalarDefectSquareTimeConstant n).comp continuous_fst
  have hs : Continuous (fun z : ℝ × ℝ =>
      Real.sqrt (scalarDefectSquareTimeConstant n z.1 + 2 * z.1 ^ 2)) := by
    fun_prop
  unfold scalarSolitonL1Threshold
  exact continuous_const.min ((continuous_snd.div_const 6).min
    ((continuous_snd.div (continuous_const.mul (hs.add continuous_const))
      (fun z => by
        change 4 * (Real.sqrt (scalarDefectSquareTimeConstant n z.1 + 2 * z.1 ^ 2) + 1) ≠ 0
        positivity)).pow 2))

/-- Compact entropy budgets admit one positive parameter before any geometry.
The compact lower-bound theorem also covers an empty budget set. -/
theorem exists_uniform_scalarSolitonL1Error_le_on_isCompact (n : ℕ)
    {B : Set ℝ} (hB : IsCompact B) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ Y ∈ B, ∀ δ ∈ Ioc (0 : ℝ) η,
      δ ≤ 1 / 4 ∧ scalarSolitonL1Error n Y δ ≤ ε := by
  have hc : Continuous (fun Y => scalarSolitonL1Threshold n Y ε) :=
    (continuous_scalarSolitonL1Threshold n).comp (continuous_id.prodMk continuous_const)
  obtain ⟨η, hη, hbound⟩ := hB.exists_forall_le' hc.continuousOn
    (fun Y _ => scalarSolitonL1Threshold_pos n Y hε)
  refine ⟨η, hη, ?_⟩
  intro Y hY δ hδ
  have hs : δ ≤ scalarSolitonL1Threshold n Y ε := hδ.2.trans (hbound Y hY)
  exact ⟨hs.trans (min_le_left _ _), scalarSolitonL1Error_le_of_le_threshold n Y hε hs⟩

end RicciFlow.Bamler.Structure
