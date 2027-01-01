/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.EllipticBootstrap.SchauderConstants

/-! # Schauder constants uniform over a bounded ellipticity class -/

noncomputable section
open Set Metric
open scoped NNReal
namespace DifferentialGeometry.HarmonicRadius
open Analysis Analysis.Schauder Analysis.Parabolic.Euclidean

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "BC" => BoundedContinuousFunction E ℝ

/-- The two-sided quadratic-form bound on the principal part in a fixed Euclidean basis. -/
def HasEllipticityBounds (A : Matrix (Fin n) (Fin n) ℝ) (l L : ℝ) : Prop :=
  let T := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A
  ∀ v : E, l * ‖v‖ ^ 2 ≤ inner ℝ v (T v) ∧ inner ℝ v (T v) ≤ L * ‖v‖ ^ 2

private theorem heatDuhamelConst_mono {α : ℝ≥0} (hα : α < 1)
    {K K' B B' : ℝ≥0} (hK : K ≤ K') (hB : B ≤ B') :
    heatDuhamelConstSchauderConst (V := E) α K B 1 ≤
      heatDuhamelConstSchauderConst (V := E) α K' B' 1 := by
  obtain ⟨c, rfl⟩ := exists_add_of_le hK
  obtain ⟨d, rfl⟩ := exists_add_of_le hB
  rw [heatDuhamelConstSchauderConst_add hα _ _ _ _ (by norm_num)]
  exact le_self_add

private theorem exists_frozen_bounds {α : ℝ≥0} (hα : α < 1) {l L : ℝ}
    (hl : 0 < l) (hL : 0 ≤ L) (K B M : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (A : Matrix (Fin n) (Fin n) ℝ) (hp : A.PosDef),
      HasEllipticityBounds A l L → ∀ u : BC, ‖u‖₊ ≤ M →
      spdLaplacianSchauderConst A hp α K B u ≤ C ∧
        spdLaplacianSchauderDefectConst A hp α K B ≤ C := by
  let R := max 1 (Real.toNNReal (Real.sqrt l)⁻¹)
  let J := Real.toNNReal (Real.sqrt L)
  let v : BC := BoundedContinuousFunction.const E (M : ℝ)
  let T := heatSupSchauderConst (V := E) 1 v + heatDuhamelConstSchauderConst (V := E) α
    (K * J ^ (α : ℝ)) B 1
  refine ⟨T + R * T + R ^ 2 * T + R ^ 2 * (T * R ^ (α : ℝ)), ?_⟩
  intro A hp ha u hu
  let S := spdSqrtEquiv A hp
  have hj : ‖(S : E →L[ℝ] E)‖₊ ≤ J := NNReal.coe_le_coe.mp
    ((spdSqrt_norm_le A hp hL (fun x => (ha x).2)).trans (Real.le_coe_toNNReal _))
  have hr : max 1 ‖(S.symm : E →L[ℝ] E)‖₊ ≤ R :=
    max_le_max_left _ (NNReal.coe_le_coe.mp
      ((spdSqrt_inv_le A hp hl (fun x => (ha x).1)).trans (Real.le_coe_toNNReal _)))
  have hd := heatDuhamelConst_mono (n := n) hα
    (mul_le_mul_of_nonneg_left (NNReal.rpow_le_rpow hj α.coe_nonneg) (zero_le (a := K))) (le_refl B)
  have hh : heatSupSchauderConst (V := E) 1 (linPullBoundedContinuousFunction S u) ≤
      heatSupSchauderConst (V := E) 1 v := by
    apply heatSupSchauderConst_one_mono
    simpa [v, norm_linPullBoundedContinuousFunction] using (show ‖u‖ ≤ (M : ℝ) from hu)
  have ht := add_le_add hh hd
  have hdt := hd.trans (le_add_left le_rfl : _ ≤ T)
  constructor
  · unfold spdLaplacianSchauderConst contDiffHolderLinearEquivConst laplacianSchauderConst
    dsimp only
    gcongr
  · unfold spdLaplacianSchauderDefectConst contDiffHolderLinearEquivConst
    dsimp only
    gcongr

/-- A single oscillation allowance makes the absorption denominator at least one half
for every matrix in the ellipticity class. -/
theorem exists_uniform_coefficient_allowance {α : ℝ≥0} (hα : α < 1)
    {l L : ℝ} (hl : 0 < l) (hL : 0 ≤ L) :
    ∃ t : ℝ≥0, 0 < t ∧ ∀ (A : Matrix (Fin n) (Fin n) ℝ) (hp : A.PosDef),
      HasEllipticityBounds A l L → spdLaplacianSchauderDefectConst A hp α
        (∑ _i : Fin n, ∑ _j : Fin n, (t + t)) (∑ _i : Fin n, ∑ _j : Fin n, t) ≤ 1 / 2 := by
  let K := ∑ _i : Fin n, ∑ _j : Fin n, (1 + 1 : ℝ≥0)
  let B := ∑ _i : Fin n, ∑ _j : Fin n, (1 : ℝ≥0)
  obtain ⟨D, hD⟩ := exists_frozen_bounds (n := n) hα hl hL K B 0
  let t := (2 * (1 + D))⁻¹
  refine ⟨t, inv_pos.mpr (by positivity), ?_⟩
  intro A hp ha
  have h := (hD A hp ha 0 (by simp)).2
  have hK : (∑ _i : Fin n, ∑ _j : Fin n, (t + t)) = t * K := by simp [K]; ring
  have hB : (∑ _i : Fin n, ∑ _j : Fin n, t) = t * B := by simp [B]; ring
  rw [hK, hB, spdLaplacianSchauderDefectConst_nnreal_mul]
  apply (mul_le_mul_of_nonneg_left h (zero_le (a := t))).trans
  change (2 * (1 + D))⁻¹ * D ≤ _
  rw [inv_mul_le_iff₀ (by positivity : (0 : ℝ≥0) < 2 * (1 + D))]
  apply NNReal.coe_le_coe.mp
  push_cast
  linarith

theorem exists_uniform_spdSchauder_bound {α : ℝ≥0} (hα : α < 1) {l L : ℝ}
    (hl : 0 < l) (hL : 0 ≤ L) (K B M : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (A : Matrix (Fin n) (Fin n) ℝ) (hp : A.PosDef),
      HasEllipticityBounds A l L → ∀ u : BC, ‖u‖₊ ≤ M →
        spdLaplacianSchauderConst A hp α K B u ≤ C := by
  obtain ⟨C, hC⟩ := exists_frozen_bounds (n := n) hα hl hL K B M
  exact ⟨C, fun A hp ha u hu => (hC A hp ha u hu).1⟩

end DifferentialGeometry.HarmonicRadius
