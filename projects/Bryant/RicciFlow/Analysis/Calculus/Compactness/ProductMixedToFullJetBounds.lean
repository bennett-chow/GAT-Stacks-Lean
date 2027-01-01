/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.WithinProductMixedJets
import RicciFlow.Analysis.Calculus.LinearDerivativeRecursion

/-! # Full joint jet bounds on products with two closed factors -/
set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff
namespace RicciFlow.Analysis.Calculus.Compactness
variable {E P F α : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Uniform bounds for the mixed within-jets of an arbitrary family imply bounds
for its full joint within-jets, on the same observation set and including all
closed faces. Constants are chosen before the family index. -/
theorem exists_uniform_full_jet_bound_of_product_mixed
    {S : Set E} {T : Set P} {Q : Set (E × P)}
    (hS : UniqueDiffOn ℝ S) (hT : UniqueDiffOn ℝ T)
    (haccS : S ⊆ closure (interior S)) (haccT : T ⊆ closure (interior T))
    (hQ : Q ⊆ S ×ˢ T) (f : α → E × P → F)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) (S ×ˢ T))
    (hbound : ∀ m n, ∃ B : ℝ, 0 ≤ B ∧ ∀ i, ∀ p ∈ Q,
      ‖iteratedFDerivWithin ℝ m
        (fun x => iteratedFDerivWithin ℝ n (fun y => f i (x, y)) T p.2) S p.1‖ ≤ B)
    (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i, ∀ p ∈ Q,
      ‖iteratedFDerivWithin ℝ k (f i) (S ×ˢ T) p‖ ≤ B := by
  let H (v : E × P → F) (m n : ℕ) (p : E × P) :=
    iteratedFDerivWithin ℝ m
      (fun x => iteratedFDerivWithin ℝ n (fun y => v (x, y)) T p.2) S p.1
  let (m n : ℕ) : NormedAddCommGroup
      ((E × P) →L[ℝ] (E [×m]→L[ℝ] (P [×n]→L[ℝ] F))) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let (m n : ℕ) : NormedSpace ℝ
      ((E × P) →L[ℝ] (E [×m]→L[ℝ] (P [×n]→L[ℝ] F))) :=
    ContinuousLinearMap.toNormedSpace
  let A (m n : ℕ) : (E [×m + 1]→L[ℝ] (P [×n]→L[ℝ] F)) →L[ℝ]
      ((E × P) →L[ℝ] (E [×m]→L[ℝ] (P [×n]→L[ℝ] F))) :=
    ((ContinuousLinearMap.compL ℝ (E × P) E (E [×m]→L[ℝ] (P [×n]→L[ℝ] F))).flip
      (ContinuousLinearMap.fst ℝ E P)).comp
      (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (m + 1) => E) (P [×n]→L[ℝ] F)).toContinuousLinearEquiv.toContinuousLinearMap
  let C (n : ℕ) := (continuousMultilinearCurryLeftEquiv ℝ
    (fun _ : Fin (n + 1) => P) F).toContinuousLinearEquiv.toContinuousLinearMap
  let D (m n : ℕ) :=
    (ContinuousLinearMap.flipMultilinearEquiv ℝ
      (fun _ : Fin m => E) P (P [×n]→L[ℝ] F)).symm.toContinuousLinearMap
  let X (m n : ℕ) : (E [×m]→L[ℝ] (P [×n + 1]→L[ℝ] F)) →L[ℝ]
      ((E × P) →L[ℝ] (E [×m]→L[ℝ] (P [×n]→L[ℝ] F))) :=
    ((ContinuousLinearMap.compL ℝ (E × P) P (E [×m]→L[ℝ] (P [×n]→L[ℝ] F))).flip
      (ContinuousLinearMap.snd ℝ E P)).comp ((D m n).comp
        (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin m => E)
          (P [×n + 1]→L[ℝ] F) (P →L[ℝ] (P [×n]→L[ℝ] F)) (C n)))
  have hu := hS.prod hT
  have hs (v : E × P → F) (hv : ContDiffOn ℝ ∞ v (S ×ˢ T)) (m n : ℕ) :
      ContDiffOn ℝ ∞ (H v m n) (S ×ˢ T) :=
    contDiffOn_product_mixed_within_jet hS hT hv m n
  have hd (v : E × P → F) (hv : ContDiffOn ℝ ∞ v (S ×ˢ T)) (m n : ℕ) :
      EqOn (fderivWithin ℝ (H v m n) (S ×ˢ T))
        (fun p => A m n (H v (m + 1) n p) + X m n (H v m (n + 1) p)) (S ×ˢ T) := by
    intro p hp
    exact fderivWithin_product_mixed_jet hS hT haccS haccT hv m n hp
  have hsucc (v : E × P → F) (hv : ContDiffOn ℝ ∞ v (S ×ˢ T))
      (r m n : ℕ) (p : E × P) (hp : p ∈ S ×ˢ T) :
      iteratedFDerivWithin ℝ (r + 1) (H v m n) (S ×ˢ T) p =
        (continuousMultilinearCurryRightEquiv' ℝ r (E × P)
          (E [×m]→L[ℝ] (P [×n]→L[ℝ] F))).symm
          ((A m n).compContinuousMultilinearMap
            (iteratedFDerivWithin ℝ r (H v (m + 1) n) (S ×ˢ T) p) +
          (X m n).compContinuousMultilinearMap
            (iteratedFDerivWithin ℝ r (H v m (n + 1)) (S ×ˢ T) p)) :=
    iteratedFDerivWithin_succ_of_linear_decomposition hu (H v m n)
      (H v (m + 1) n) (H v m (n + 1)) (A m n) (X m n) r hp
      ((hs v hv (m + 1) n p hp).of_le (by exact_mod_cast le_top))
      ((hs v hv m (n + 1) p hp).of_le (by exact_mod_cast le_top)) (hd v hv m n)
  have hall (r : ℕ) : ∀ m n, ∃ B : ℝ, 0 ≤ B ∧ ∀ i, ∀ p ∈ Q,
      ‖iteratedFDerivWithin ℝ r (H (f i) m n) (S ×ˢ T) p‖ ≤ B := by
    induction r with
    | zero =>
      intro m n
      obtain ⟨B, hB, hb⟩ := hbound m n
      refine ⟨B, hB, ?_⟩
      intro i p hp
      simpa only [iteratedFDerivWithin_zero_eq_comp, Function.comp_apply,
        LinearIsometryEquiv.norm_map] using hb i p hp
    | succ r ih =>
      intro m n
      obtain ⟨Ba, hBa, hba⟩ := ih (m + 1) n
      obtain ⟨Bx, hBx, hbx⟩ := ih m (n + 1)
      refine ⟨‖A m n‖ * Ba + ‖X m n‖ * Bx,
        add_nonneg (mul_nonneg (norm_nonneg _) hBa) (mul_nonneg (norm_nonneg _) hBx), ?_⟩
      intro i p hp
      rw [hsucc (f i) (hf i) r m n p (hQ hp),
        (continuousMultilinearCurryRightEquiv' ℝ r (E × P)
          (E [×m]→L[ℝ] (P [×n]→L[ℝ] F))).symm.norm_map]
      exact (norm_add_le _ _).trans (add_le_add
        ((ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
          (mul_le_mul_of_nonneg_left (hba i p hp) (norm_nonneg _)))
        ((ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
          (mul_le_mul_of_nonneg_left (hbx i p hp) (norm_nonneg _))))
  let L : (E [×0]→L[ℝ] (P [×0]→L[ℝ] F)) →L[ℝ] F :=
    (continuousMultilinearCurryFin0 ℝ P F).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (continuousMultilinearCurryFin0 ℝ E
        (P [×0]→L[ℝ] F)).toContinuousLinearEquiv.toContinuousLinearMap
  obtain ⟨B, hB, hb⟩ := hall k 0 0
  refine ⟨‖L‖ * B, mul_nonneg (norm_nonneg _) hB, ?_⟩
  intro i p hp
  have hid : L.compContinuousMultilinearMap
      (iteratedFDerivWithin ℝ k (H (f i) 0 0) (S ×ˢ T) p) =
      iteratedFDerivWithin ℝ k (f i) (S ×ˢ T) p := by
    rw [← L.iteratedFDerivWithin_comp_left
      ((hs (f i) (hf i) 0 0 p (hQ hp)).of_le (by exact_mod_cast le_top)) hu (hQ hp) le_rfl]
    rfl
  rw [← hid]
  exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
    (mul_le_mul_of_nonneg_left (hb i p hp) (norm_nonneg _))

end RicciFlow.Analysis.Calculus.Compactness
