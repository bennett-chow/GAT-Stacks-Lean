/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.EuclideanLifting.SchauderEllipticity
import RicciFlow.CheegerNaber2015.HarmonicRadius.EllipticBootstrap.FamilyEstimate

/-! # Interior Hessian estimates for harmonic functions with varying principal matrices -/

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace DifferentialGeometry.HarmonicRadius
open Analysis Analysis.Schauder Analysis.Parabolic.Euclidean

variable {n : ℕ} [NeZero n]
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "BC" => BoundedContinuousFunction E ℝ
local notation "D" => E →L[ℝ] ℝ
local notation "b" => EuclideanSpace.basisFun (Fin n) ℝ

theorem exists_uniform_lipschitz_freeze_ball (c : E) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (Λ : ℝ≥0) {α t : ℝ≥0} (hα : α < 1) (ht : 0 < t) :
    ∃ R : ℝ, 0 < R ∧ R < R₀ ∧ ∀ f : E → ℝ, LipschitzOnWith Λ f (ball c R₀) →
      HolderOnWith t α f (ball c R) ∧ ∀ x ∈ ball c R, dist (f c) (f x) ≤ t := by
  let F (x : E) := (Λ : ℝ) • x
  have hd (x y : E) : dist (F x) (F y) = (Λ : ℝ) * dist x y := by
    simp only [F, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg Λ.coe_nonneg]
  have hF : LipschitzWith Λ F := LipschitzWith.of_dist_le_mul fun x y => (hd x y).le
  obtain ⟨R, hR, hRR, hH, hO⟩ := exists_holder_coefficient_ball c hR₀
    (fun (_ _ : Fin n) => F) (fun _ _ => hF.lipschitzOnWith) hα ht
  refine ⟨R, hR, hRR, fun f hf => ?_⟩
  have hsub := ball_subset_ball (x := c) hRR.le
  have hle x (hx : x ∈ ball c R₀) y (hy : y ∈ ball c R₀) :
      dist (f x) (f y) ≤ dist (F x) (F y) := hd x y ▸ hf.dist_le_mul x hx y hy
  refine ⟨holderOnWith_iff_dist_bound_real.mpr (fun x hx y hy =>
    (hle x (hsub hx) y (hsub hy)).trans ((hH 0 0).dist_le hx hy)), fun x hx =>
      (hle c (mem_ball_self hR₀) x (hsub hx)).trans (hO 0 0 x hx)⟩

omit [NeZero n] in
theorem exists_uniform_ballSchauder_bound (c : E) {r R l L : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (hl : 0 < l) (hL : 0 ≤ L) {α : ℝ≥0} (hα : α < 1) (A Ka osc : Fin n → Fin n → ℝ≥0)
    (Kf Kdu Kχ₂ Ku Mf Mu Md : ℝ≥0) : ∃ C : ℝ≥0,
      ∀ (a : Fin n → Fin n → BC) (hp : Matrix.PosDef (fun i j => a i j c)),
      HasEllipticityBounds (fun i j => a i j c) l L →
      spdLaplacianSchauderDefectConst (fun i j => a i j c) hp α
        (∑ i, ∑ j, (osc i j + Ka i j)) (∑ i, ∑ j, osc i j) ≤ 1 / 2 →
      ∀ (f u : BC) (du : BoundedContinuousFunction E D),
      ‖f‖₊ ≤ Mf → ‖u‖₊ ≤ Mu → ‖du‖₊ ≤ Md →
      variableBallInteriorSchauderConst c hr hrR a c hp α A Ka osc Kf Kdu Kχ₂ Ku f u du ≤ C := by
  let χ := ballCutoffBoundedContinuousFunction c hr hrR
  let J := ‖ballCutoffFDerivBoundedContinuousFunction c hr hrR‖₊
  let J₂ := Real.toNNReal (ballCutoffFDeriv2Bound r R)
  let K := ‖χ‖₊ * Kf + Mf * ballCutoffHolderConst r R +
    matrixCutoffCommutatorHolderConst A Ka (ballCutoffFDerivHolderConst r R) Kdu Kχ₂ Ku J Md J₂ Mu
  let B := ‖χ‖₊ * Mf + matrixCutoffCommutatorSupConst A J Md J₂ Mu
  obtain ⟨C, hC⟩ := exists_uniform_spdSchauder_bound (n := n) hα hl hL K B (‖χ‖₊ * Mu)
  refine ⟨C / (1 / 2), ?_⟩
  intro a hp ha hδ f u du hf hu hd
  unfold variableBallInteriorSchauderConst
  have hden : (1 / 2 : ℝ≥0) ≤ 1 - spdLaplacianSchauderDefectConst (fun i j => a i j c) hp α
      (∑ i, ∑ j, (osc i j + Ka i j)) (∑ i, ∑ j, osc i j) := by
    apply le_tsub_of_add_le_left
    have hh := add_le_add_right hδ (1 / 2)
    simpa only [show (1/2 : ℝ≥0) + 1/2 = 1 by norm_num, add_comm] using hh
  apply (div_le_div_of_nonneg_left (zero_le (a := _)) (by norm_num : (0 : ℝ≥0) < 1 / 2)
    hden).trans
  apply div_le_div_of_nonneg_right _ (zero_le (a := _))
  apply (spdLaplacianSchauderConst_mono hα hp ?_ ?_ (le_refl _)).trans
      (hC _ hp ha (cutoffValue χ u) ?_)
  · unfold variableBallCutoffSourceHolderConst variableCutoffSourceHolderConst
        cutoffValueHolderConst
    unfold K matrixCutoffCommutatorHolderConst
    dsimp only [χ, J, J₂]
    gcongr
  · unfold variableBallCutoffSourceSupConst variableCutoffSourceSupConst cutoffValueSupConst
    unfold B matrixCutoffCommutatorSupConst
    dsimp only [χ, J, J₂]
    gcongr
  · exact_mod_cast (norm_cutoffValue_le χ u).trans (mul_le_mul_of_nonneg_left
        (show ‖u‖ ≤ (Mu : ℝ) from hu) (norm_nonneg _))

end DifferentialGeometry.HarmonicRadius
