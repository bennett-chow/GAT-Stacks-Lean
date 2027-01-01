/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.CylinderDifferential
import RicciFlow.Analysis.Calculus.LinearDerivativeRecursion

/-! # Uniform full within-jet bounds from actual mixed-jet bounds -/

set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff
namespace RicciFlow.Analysis.Calculus.Compactness
open DifferentialGeometry.Analysis
variable {E F α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Uniform bounds for every actual mixed time/spatial derivative give uniform
bounds for every full spacetime within-derivative on the same observation set.
The family is arbitrary, the bound precedes its index, and both original closed
time faces are retained. -/
theorem exists_uniform_full_jet_bound_of_mixed
    {J : Set ℝ} {U : Set E} {S : Set (ℝ × E)}
    (hJ : UniqueDiffOn ℝ J) (hacc : J ⊆ closure (interior J)) (hU : IsOpen U)
    (hS : S ⊆ J ×ˢ U) (f : α → ℝ → E → F)
    (hf : ∀ i, ContDiffOn ℝ ∞ (Function.uncurry (f i)) (J ×ˢ U))
    (hbound : ∀ k j, ∃ B : ℝ, 0 ≤ B ∧ ∀ i, ∀ p ∈ S,
      ‖iteratedFDeriv ℝ j
        (fun y => iteratedDerivWithin k (fun t => f i t y) J p.1) p.2‖ ≤ B)
    (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i, ∀ p ∈ S,
      ‖iteratedFDerivWithin ℝ n (Function.uncurry (f i)) (J ×ˢ U) p‖ ≤ B := by
  let H (v : ℝ → E → F) (k j : ℕ) (p : ℝ × E) :=
    iteratedFDeriv ℝ j (fun y => iteratedDerivWithin k (fun t => v t y) J p.1) p.2
  let (j : ℕ) : NormedAddCommGroup ((ℝ × E) →L[ℝ] (E [×j]→L[ℝ] F)) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let (j : ℕ) : NormedSpace ℝ ((ℝ × E) →L[ℝ] (E [×j]→L[ℝ] F)) :=
    ContinuousLinearMap.toNormedSpace
  let T (j : ℕ) : (E [×j]→L[ℝ] F) →L[ℝ] ((ℝ × E) →L[ℝ] (E [×j]→L[ℝ] F)) :=
    ContinuousLinearMap.smulRightL ℝ (ℝ × E) (E [×j]→L[ℝ] F)
      (ContinuousLinearMap.fst ℝ ℝ E)
  let X (j : ℕ) : (E [×j + 1]→L[ℝ] F) →L[ℝ] ((ℝ × E) →L[ℝ] (E [×j]→L[ℝ] F)) :=
    ((ContinuousLinearMap.compL ℝ (ℝ × E) E (E [×j]→L[ℝ] F)).flip
      (ContinuousLinearMap.snd ℝ ℝ E)).comp
      (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (j + 1) => E) F).toContinuousLinearEquiv.toContinuousLinearMap
  have hu : UniqueDiffOn ℝ (J ×ˢ U) := hJ.prod hU.uniqueDiffOn
  have hs (v : ℝ → E → F) (hv : ContDiffOn ℝ ∞ (Function.uncurry v) (J ×ˢ U))
      (k j : ℕ) : ContDiffOn ℝ ∞ (H v k j) (J ×ˢ U) :=
    spatial_iteratedFDeriv_contDiffOn
      (G := fun t y => iteratedDerivWithin k (fun s => v s y) J t) hU
      (time_iteratedDerivWithin_contDiffOn hJ hU hv k) j
  have hd (v : ℝ → E → F) (hv : ContDiffOn ℝ ∞ (Function.uncurry v) (J ×ˢ U))
      (k j : ℕ) : EqOn (fderivWithin ℝ (H v k j) (J ×ˢ U))
      (fun p => T j (H v (k + 1) j p) + X j (H v k (j + 1) p)) (J ×ˢ U) := by
    intro p hp
    exact fderivWithin_mixed_jet hJ hacc hU hv k j hp
  have hsucc (v : ℝ → E → F) (hv : ContDiffOn ℝ ∞ (Function.uncurry v) (J ×ˢ U))
      (m k j : ℕ) (p : ℝ × E) (hp : p ∈ J ×ˢ U) :
      iteratedFDerivWithin ℝ (m + 1) (H v k j) (J ×ˢ U) p =
        (continuousMultilinearCurryRightEquiv' ℝ m (ℝ × E) (E [×j]→L[ℝ] F)).symm
          ((T j).compContinuousMultilinearMap
            (iteratedFDerivWithin ℝ m (H v (k + 1) j) (J ×ˢ U) p) +
          (X j).compContinuousMultilinearMap
            (iteratedFDerivWithin ℝ m (H v k (j + 1)) (J ×ˢ U) p)) := by
    exact iteratedFDerivWithin_succ_of_linear_decomposition hu (H v k j)
      (H v (k + 1) j) (H v k (j + 1)) (T j) (X j) m hp
      ((hs v hv (k + 1) j p hp).of_le (by exact_mod_cast le_top))
      ((hs v hv k (j + 1) p hp).of_le (by exact_mod_cast le_top)) (hd v hv k j)
  have hall (m : ℕ) : ∀ k j, ∃ B : ℝ, 0 ≤ B ∧ ∀ i, ∀ p ∈ S,
      ‖iteratedFDerivWithin ℝ m (H (f i) k j) (J ×ˢ U) p‖ ≤ B := by
    induction m with
    | zero =>
      intro k j
      obtain ⟨B, hB, hb⟩ := hbound k j
      refine ⟨B, hB, ?_⟩
      intro i p hp
      change ‖(continuousMultilinearCurryFin0 ℝ (ℝ × E)
        (E [×j]→L[ℝ] F)).symm (H (f i) k j p)‖ ≤ B
      rw [(continuousMultilinearCurryFin0 ℝ (ℝ × E) (E [×j]→L[ℝ] F)).symm.norm_map]
      exact hb i p hp
    | succ m ih =>
      intro k j
      obtain ⟨Bt, hBt, hbt⟩ := ih (k + 1) j
      obtain ⟨Bx, hBx, hbx⟩ := ih k (j + 1)
      refine ⟨‖T j‖ * Bt + ‖X j‖ * Bx,
        add_nonneg (mul_nonneg (norm_nonneg _) hBt) (mul_nonneg (norm_nonneg _) hBx), ?_⟩
      intro i p hp
      rw [hsucc (f i) (hf i) m k j p (hS hp),
        (continuousMultilinearCurryRightEquiv' ℝ m (ℝ × E) (E [×j]→L[ℝ] F)).symm.norm_map]
      exact (norm_add_le _ _).trans (add_le_add
        ((ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
          (mul_le_mul_of_nonneg_left (hbt i p hp) (norm_nonneg _)))
        ((ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
          (mul_le_mul_of_nonneg_left (hbx i p hp) (norm_nonneg _))))
  let L : (E [×0]→L[ℝ] F) →L[ℝ] F :=
    (continuousMultilinearCurryFin0 ℝ E F).toContinuousLinearEquiv.toContinuousLinearMap
  obtain ⟨B, hB, hb⟩ := hall n 0 0
  refine ⟨‖L‖ * B, mul_nonneg (norm_nonneg _) hB, ?_⟩
  intro i p hp
  have hid : L.compContinuousMultilinearMap
      (iteratedFDerivWithin ℝ n (H (f i) 0 0) (J ×ˢ U) p) =
        iteratedFDerivWithin ℝ n (Function.uncurry (f i)) (J ×ˢ U) p := by
    rw [← L.iteratedFDerivWithin_comp_left
      ((hs (f i) (hf i) 0 0 p (hS hp)).of_le (by exact_mod_cast le_top)) hu (hS hp) le_rfl]
    rfl
  rw [← hid]
  exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
    (mul_le_mul_of_nonneg_left (hb i p hp) (norm_nonneg _))
end RicciFlow.Analysis.Calculus.Compactness
