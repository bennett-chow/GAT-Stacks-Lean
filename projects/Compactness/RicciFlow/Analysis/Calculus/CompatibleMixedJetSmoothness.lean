/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.TimeJet.SliceBootstrap
import Mathlib.Analysis.Normed.Module.Multilinear.Curry

/-! # Joint smoothness from a compatible continuous mixed-jet family -/
set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff
namespace RicciFlow.Analysis.Calculus
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A continuous mixed-jet family satisfying its actual time and spatial
successor derivative identities is jointly smooth on a closed time slab times
an open spatial domain. No extension through the time endpoints is required. -/
theorem contDiffOn_compatible_mixed_jets
    {a b : ℝ} (hab : a < b) {U : Set E} (hU : IsOpen U)
    (g : ℕ → ∀ m : ℕ, ℝ × E → E [×m]→L[ℝ] F)
    (hcont : ∀ k m, ContinuousOn (g k m) (Icc a b ×ˢ U))
    (htime : ∀ k m, ∀ p ∈ Icc a b ×ˢ U,
      HasDerivWithinAt (fun s => g k m (s, p.2)) (g (k + 1) m p) (Icc a b) p.1)
    (hspace : ∀ k m, ∀ p ∈ Icc a b ×ˢ U,
      HasFDerivAt (fun y => g k m (p.1, y))
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) F
          (g k (m + 1) p)) p.2) :
    ∀ k m, ContDiffOn ℝ ∞ (g k m) (Icc a b ×ˢ U) := by
  have hall (q : ℕ) : ∀ k m, ContDiffOn ℝ q (g k m) (Icc a b ×ˢ U) := by
    induction q with
    | zero => exact fun k m => contDiffOn_zero.mpr (hcont k m)
    | succ q ih =>
      intro k m
      let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) F
      have hW : ContDiffOn ℝ q (fun p => e (g k (m + 1) p)) (Icc a b ×ˢ U) :=
        e.contDiff.comp_contDiffOn (ih k (m + 1))
      have h := DifferentialGeometry.Analysis.contDiffIcc_succ
        (G := fun t x => g k m (t, x)) hab hU
        (htime k m) (hspace k m) (ih (k + 1) m) hW
      simpa only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one] using h
  intro k m
  rw [contDiffOn_infty]
  exact fun q => hall q k m

end RicciFlow.Analysis.Calculus
