/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.PolarJets

/-! # Separating the radial derivative in a smooth product chart

In each positive-order mixed derivative of a function on `ℝ × E`, either all
directions lie in the second factor, or one derivative can be applied first in
the direction `(1,0)`. Symmetry of the real smooth Fréchet derivative lets the
latter terms be estimated using one fewer derivative of the evolution equation.
-/

noncomputable section
open Set Filter Topology Finset
open scoped ContDiff
open DifferentialGeometry
namespace BryantBlueprint

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivatives involving only angular test directions. -/
def angularJet (H : ℝ × E → F) (k : ℕ) (p : ℝ × E) :=
  (iteratedFDeriv ℝ k H p).compContinuousLinearMap (fun _ => ContinuousLinearMap.inr ℝ ℝ E)

/-- Differentiation with respect to the first, real, coordinate. -/
def timePartial (H : ℝ × E → F) (p : ℝ × E) : F := fderiv ℝ H p (1, 0)

private theorem jet_bound_radial_first {H : ℝ × E → F} {p : ℝ × E} (hs : ContDiffAt ℝ ∞ H p)
    {k : ℕ} (w : Fin (k + 1) → ℝ × E) (hw : (w 0).2 = 0) :
    ‖iteratedFDeriv ℝ (k + 1) H p w‖ ≤
      ‖iteratedFDeriv ℝ k (timePartial H) p‖ * ∏ i, ‖w i‖ := by
  have hw₀ : w 0 = (w 0).1 • ((1, 0) : ℝ × E) := by ext <;> simp [hw]
  rw [iteratedFDeriv_succ_apply_left, hw₀, map_smul,
    DifferentialGeometry.fderiv_iter_apply hs, smul_apply, norm_smul]
  have h := (iteratedFDeriv ℝ k (timePartial H) p).le_opNorm (Fin.tail w)
  have hn : ‖(w 0).1‖ ≤ ‖w 0‖ := norm_fst_le _
  rw [Fin.prod_univ_succ]
  calc
    _ ≤ ‖w 0‖ * (‖iteratedFDeriv ℝ k (timePartial H) p‖ * ∏ i, ‖Fin.tail w i‖) :=
      mul_le_mul hn h (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp only [Fin.tail]; ring

/-- A full mixed jet is bounded by the pure angular jet and the preceding full jet
of the radial derivative. The factor counts the coordinatewise multilinear expansion. -/
theorem norm_jet_le_angular_radial {H : ℝ × E → F} {p : ℝ × E} (hs : ContDiffAt ℝ ∞ H p)
    (k : ℕ) :
    ‖iteratedFDeriv ℝ (k + 1) H p‖ ≤ (2 : ℝ) ^ (k + 1) *
      max ‖angularJet H (k + 1) p‖ ‖iteratedFDeriv ℝ k (timePartial H) p‖ := by
  classical
  let T := iteratedFDeriv ℝ (k + 1) H p
  let B := max ‖angularJet H (k + 1) p‖ ‖iteratedFDeriv ℝ k (timePartial H) p‖
  have hB : 0 ≤ B := (norm_nonneg _).trans (le_max_left ..)
  apply ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg (by positivity) hB)
  intro v
  let r : Fin (k + 1) → ℝ × E := fun i => ((v i).1, 0)
  let a : Fin (k + 1) → ℝ × E := fun i => (0, (v i).2)
  have hv : v = r + a := by ext i <;> simp [r, a]
  have hb (s : Finset (Fin (k + 1))) : ‖T (s.piecewise r a)‖ ≤ B * ∏ i, ‖v i‖ := by
    rcases s.eq_empty_or_nonempty with h | ⟨i, hi⟩
    · subst s
      simp only [Finset.piecewise_empty]
      have he : T a = angularJet H (k + 1) p (fun i => (v i).2) := rfl
      rw [he]
      apply ((angularJet H (k + 1) p).le_opNorm _).trans
      gcongr
      · exact le_max_left ..
      · exact norm_snd_le _
    · let σ := Equiv.swap 0 i
      let w := (s.piecewise r a) ∘ σ
      have hsym := congrArg (fun K => K (s.piecewise r a))
        (DifferentialGeometry.iterFDeriv_perm hs σ)
      have he : T w = T (s.piecewise r a) := by
        simpa only [T, w, Function.comp_def, ContinuousMultilinearMap.domDomCongr_apply] using hsym
      have hw : (w 0).2 = 0 := by simp [w, σ, Finset.piecewise, hi, r]
      rw [← he]
      apply (jet_bound_radial_first hs w hw).trans
      have hnorm (j : Fin (k + 1)) : ‖w j‖ ≤ ‖v (σ j)‖ := by
        by_cases hj : σ j ∈ s
        · simpa [w, Finset.piecewise, hj, r] using (norm_fst_le (v (σ j)))
        · simpa [w, Finset.piecewise, hj, a] using (norm_snd_le (v (σ j)))
      have hprod : ∏ j, ‖w j‖ ≤ ∏ j, ‖v (σ j)‖ := by gcongr with j; exact hnorm j
      rw [Equiv.prod_comp σ (fun j => ‖v j‖)] at hprod
      exact mul_le_mul (le_max_right ..) hprod (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) hB
  change ‖T v‖ ≤ _
  calc
    ‖T v‖ = ‖∑ s : Finset (Fin (k + 1)), T (s.piecewise r a)‖ := by
      conv_lhs => rw [hv]
      exact congrArg norm (T.toMultilinearMap.map_add_univ r a)
    _ ≤ ∑ s : Finset (Fin (k + 1)), ‖T (s.piecewise r a)‖ := norm_sum_le ..
    _ ≤ ∑ _ : Finset (Fin (k + 1)), B * ∏ i, ‖v i‖ := Finset.sum_le_sum (fun s _ => hb s)
    _ = _ := by simp [B, mul_assoc]

end BryantBlueprint
