/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.VariableCoefficient.BallInterior

/-! # Interior Schauder constants uniform over functions with bounded lower jets -/

noncomputable section
open Set Metric
open scoped NNReal
namespace DifferentialGeometry.HarmonicRadius
open Analysis Analysis.Schauder Analysis.Parabolic.Euclidean

variable {n : ℕ} [NeZero n]
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "BC" => BoundedContinuousFunction E ℝ
local notation "D" => E →L[ℝ] ℝ

omit [NeZero n] in
theorem heatSupSchauderConst_one_mono {u v : BC} (h : ‖u‖ ≤ ‖v‖) :
    heatSupSchauderConst (V := E) 1 u ≤ heatSupSchauderConst (V := E) 1 v := by
  have h1 := heatC1_nonneg (V := E)
  have h2 := heatC2_nonneg (V := E)
  have h3 := heatC3_nonneg (V := E)
  have ht := (heatScale_pos (show 0 < (1 : ℝ) by norm_num)).le
  unfold heatSupSchauderConst
  apply add_le_add
  · apply Finset.sum_le_sum
    intro j _
    rcases j with _ | _ | j
    · exact h
    · change Real.toNNReal ((heatScale 1)⁻¹ * heatC1 E * ‖u‖) ≤ _
      exact Real.toNNReal_mono (mul_le_mul_of_nonneg_left h (by positivity))
    · change Real.toNNReal ((1 : ℝ)⁻¹ * heatC2 E * ‖u‖) ≤ _
      exact Real.toNNReal_mono (mul_le_mul_of_nonneg_left h (by positivity))
  · unfold heatSupHessianHolderConst heatD2SupHolderConst
    gcongr

omit [NeZero n] in
theorem spdLaplacianSchauderConst_mono {α : ℝ≥0} (hα : α < 1)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {K K' B B' : ℝ≥0} (hK : K ≤ K') (hB : B ≤ B') {u v : BC} (hu : ‖u‖ ≤ ‖v‖) :
    spdLaplacianSchauderConst A hA α K B u ≤ spdLaplacianSchauderConst A hA α K' B' v := by
  have h0 : spdLaplacianSchauderConst A hA α K B u ≤ spdLaplacianSchauderConst A hA α K B v := by
    have hnorm : ‖linPullBoundedContinuousFunction (spdSqrtEquiv A hA) u‖ ≤
        ‖linPullBoundedContinuousFunction (spdSqrtEquiv A hA) v‖ := by
      simpa only [norm_linPullBoundedContinuousFunction] using hu
    have hh := heatSupSchauderConst_one_mono hnorm
    unfold spdLaplacianSchauderConst contDiffHolderLinearEquivConst laplacianSchauderConst
    dsimp only
    gcongr
  obtain ⟨k, rfl⟩ := exists_add_of_le hK
  obtain ⟨b, rfl⟩ := exists_add_of_le hB
  rw [spdLaplacianSchauderConst_add_source hα]
  exact h0.trans (le_self_add ..)

omit [NeZero n] in
theorem exists_uniform_variableBallInteriorSchauderConst (c : E) {r R : ℝ}
    (hr : 0 ≤ r) (hrR : r < R) (a : Fin n → Fin n → BC)
    (hA : Matrix.PosDef (fun i j => a i j c)) {α : ℝ≥0} (hα : α < 1)
    (A Ka ω : Fin n → Fin n → ℝ≥0) (Kf Kdu Kχ₂ Ku Mf Mu Md : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (f u : BC) (du : BoundedContinuousFunction E D),
      ‖f‖₊ ≤ Mf → ‖u‖₊ ≤ Mu → ‖du‖₊ ≤ Md →
      variableBallInteriorSchauderConst c hr hrR a c hA α A Ka ω Kf Kdu Kχ₂ Ku f u du ≤ C := by
  let χ := ballCutoffBoundedContinuousFunction c hr hrR
  let Kχ := ballCutoffHolderConst r R
  let J := ‖ballCutoffFDerivBoundedContinuousFunction c hr hrR‖₊
  let J₂ := Real.toNNReal (ballCutoffFDeriv2Bound r R)
  let K := ‖χ‖₊ * Kf + Mf * Kχ + matrixCutoffCommutatorHolderConst A Ka
    (ballCutoffFDerivHolderConst r R) Kdu Kχ₂ Ku J Md J₂ Mu
  let B := ‖χ‖₊ * Mf + matrixCutoffCommutatorSupConst A J Md J₂ Mu
  let v : BC := BoundedContinuousFunction.const E ((‖χ‖₊ * Mu : ℝ≥0) : ℝ)
  let δ := spdLaplacianSchauderDefectConst (fun i j => a i j c) hA α
    (∑ i, ∑ j, (ω i j + Ka i j)) (∑ i, ∑ j, ω i j)
  refine ⟨spdLaplacianSchauderConst _ hA α K B v / (1 - δ), fun f u du hf hu hd => ?_⟩
  unfold variableBallInteriorSchauderConst
  apply div_le_div_of_nonneg_right _ bot_le
  apply spdLaplacianSchauderConst_mono hα
  · unfold variableBallCutoffSourceHolderConst variableCutoffSourceHolderConst
      cutoffValueHolderConst
    unfold K matrixCutoffCommutatorHolderConst
    dsimp only [χ, Kχ, J, J₂]
    gcongr
  · unfold variableBallCutoffSourceSupConst variableCutoffSourceSupConst cutoffValueSupConst
    unfold B matrixCutoffCommutatorSupConst
    dsimp only [χ, J, J₂]
    gcongr
  · refine (norm_cutoffValue_le χ u).trans ?_
    rw [show ‖v‖ = ((‖χ‖₊ * Mu : ℝ≥0) : ℝ) by simp [v]]
    exact_mod_cast mul_le_mul_of_nonneg_left hu (show 0 ≤ ‖χ‖₊ by positivity)

end DifferentialGeometry.HarmonicRadius
