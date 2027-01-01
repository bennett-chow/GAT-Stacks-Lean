/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.FrameContraction

/-! # Coercivity of the cylindrical part of the Brendle reaction -/

noncomputable section
open scoped BigOperators
namespace BryantBlueprint

/-- In an adapted frame the matrix of `g - df ⊗ df` is diagonal with its scalar-curvature
entry in the normal direction. -/
def transverseMatrix (R : ℝ) (a b : Fin 4) : ℝ := if a = b then if a = 0 then R else 1 else 0

theorem frameInner_transverse (T : FrameMatrix) (R : ℝ) :
    frameInner (transverseMatrix R) T = R*T 0 0 + ∑ i : Fin 3, T i.succ i.succ := by
  unfold frameInner transverseMatrix
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Fin.sum_univ_succ]
  simp

theorem frameInner_transverse_self (R : ℝ) :
    frameInner (transverseMatrix R) (transverseMatrix R) = 3+R^2 := by
  rw [frameInner_transverse]
  simp [transverseMatrix, sq, add_comm]

/-- The normal row and column give exactly the missing terms in the squared norm. -/
theorem frameInner_split (T : FrameMatrix) (hs : ∀ i j, T i j = T j i) :
    frameInner T T = T 0 0 ^ 2 + 2*(∑ i : Fin 3, T 0 i.succ ^ 2) +
      ∑ i : Fin 3, ∑ j : Fin 3, T i.succ j.succ ^ 2 := by
  unfold frameInner
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp_rw [Fin.sum_univ_succ (f := fun j : Fin 4 => _)]
  simp only [Finset.sum_add_distrib, sq]
  have he (i : Fin 3) : T i.succ 0 = T 0 i.succ := hs ..
  simp only [he]
  ring

/-- The exact transverse spectral gap, allowing bounded normal terms and prescribed trace. -/
theorem cylinderReaction_le (T : FrameMatrix) {R d : ℝ}
    (hs : ∀ i j, T i j = T j i) (htrace : ∑ i, T i i = -R ^ 2)
    (hrad : ∀ i, |T 0 i| ≤ d) :
    4*frameInner (frameCurvatureAction cylinderCurvatureEntry T) T ≤
      -frameInner T T + 2*R^4 + 9*d^2 := by
  rw [frameInner_cylinder T hs, frameInner_split T hs, Fin.sum_univ_succ] at *
  let S := ∑ i : Fin 3, T i.succ i.succ
  change T 0 0 + S = -R^2 at htrace
  have heq : S = -R^2 - T 0 0 := by linarith only [htrace]
  have h₀ (i : Fin 4) : (T 0 i)^2 ≤ d^2 := by
    rw [← sq_abs (T 0 i)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hrad i) 2
  have hsum : ∑ i : Fin 3, (T 0 i.succ)^2 ≤ 3*d^2 := by
    calc
      _ ≤ ∑ _ : Fin 3, d^2 := Finset.sum_le_sum fun i _ => h₀ i.succ
      _ = _ := by simp
  have htr : S^2 ≤ 2*R^4 + 2*(T 0 0)^2 := by
    rw [heq]
    nlinarith only [sq_nonneg (R^2-T 0 0)]
  change S^2 - _ ≤ _
  linarith only [hsum, h₀ 0, htr]

/-- Brendle's leading reaction, with a uniform entrywise curvature perturbation and
the exact normal and trace errors. -/
theorem perturbed_cylinderReaction_le {Rm : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    {T : FrameMatrix} {r R d η N : ℝ} (hη : 0 ≤ η) (hN : 0 ≤ N)
    (hs : ∀ i j, T i j = T j i) (htrace : ∑ i, T i i = -R ^ 2)
    (hrad : ∀ i, |T 0 i| ≤ d) (hb : ∀ i j, |T i j| ≤ N)
    (hRm : ∀ a b i j, |r * Rm a b i j - cylinderCurvatureEntry a b i j| ≤ η) :
    4*r*frameInner (frameCurvatureAction Rm T) T ≤
      -frameInner T T + 2*R^4 + 9*d^2 + 1024*η*N^2 := by
  have h := frameCurvatureAction_error hη hN hRm hb
  have h' := (abs_le.mp h).2
  have h₀ := cylinderReaction_le T hs htrace hrad
  linarith only [h', h₀]

end BryantBlueprint
