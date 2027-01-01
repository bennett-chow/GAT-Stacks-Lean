/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.GroupAction.FiniteMapStability
import RicciFlow.Analysis.Matrix.OrthogonalCompact
import RicciFlow.Geometry.LieGroup.Orthogonal.Matrix
import RicciFlow.Analysis.Matrix.PolarBounds

/-! # Uniform correction of separated finite orthogonal almost representations

The threshold is chosen using only dimension, the finite group-order bound,
the desired Frobenius accuracy and the separation. The output is an actual
injective homomorphism. This qualitative compactness proof does not assert the
linear or explicit numerical modulus from quantitative stability theorems.
-/

noncomputable section
open scoped Matrix.Norms.L2Operator
namespace Matrix
universe u

/-- Separated maps of bounded-order finite groups with sufficiently small
Frobenius multiplicative defect are uniformly close to faithful orthogonal
representations. Constants precede the finite group and the approximate map. -/
theorem exists_uniform_near_orthogonalHom (n N : ℕ) {δ σ : ℝ}
    (hδ : 0 < δ) (hσ : 0 < σ) :
    ∃ ε > 0, ∀ (G : Type u) [Group G] [Finite G], Nat.card G ≤ N →
      ∀ f : G → orthogonalGroup (Fin n) ℝ,
        (∀ a b, a ≠ b → σ ≤ frobeniusNorm
          ((f a : Matrix (Fin n) (Fin n) ℝ) - (f b : Matrix (Fin n) (Fin n) ℝ))) →
        (∀ a b, frobeniusNorm ((f (a * b) : Matrix (Fin n) (Fin n) ℝ) -
          (f a : Matrix (Fin n) (Fin n) ℝ) * (f b : Matrix (Fin n) (Fin n) ℝ)) < ε) →
        ∃ j : G →* orthogonalGroup (Fin n) ℝ, Function.Injective j ∧
          ∀ a, frobeniusNorm
            ((f a : Matrix (Fin n) (Fin n) ℝ) - (j a : Matrix (Fin n) (Fin n) ℝ)) < δ := by
  let C : ℝ := max 1 ‖(frobeniusEuclideanEquiv (n := Fin n)).toContinuousLinearMap‖
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hbound (A : Matrix (Fin n) (Fin n) ℝ) : frobeniusNorm A ≤ C * ‖A‖ := by
    rw [← norm_frobeniusEuclideanEquiv]
    exact ((frobeniusEuclideanEquiv (n := Fin n)).toContinuousLinearMap.le_opNorm A).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg A))
  obtain ⟨ε, hε, hspec⟩ := MonoidHom.exists_uniform_near_injective_hom
    (orthogonalGroup (Fin n) ℝ) N (div_pos hδ hC) (div_pos hσ hC)
  refine ⟨ε, hε, fun G _ _ hcard f hsep hdef => ?_⟩
  have hs : ∀ a b, a ≠ b → σ / C ≤ dist (f a) (f b) := by
    intro a b hab
    rw [Subtype.dist_eq, dist_eq_norm, div_le_iff₀ hC]
    exact (hsep a b hab).trans ((hbound _).trans_eq (mul_comm _ _))
  have hd : ∀ a b, dist (f (a * b)) (f a * f b) < ε := by
    intro a b
    rw [Subtype.dist_eq, dist_eq_norm]
    exact (l2_opNorm_le_frobeniusNorm _).trans_lt (hdef a b)
  obtain ⟨j, hinj, hj⟩ := hspec G hcard f hs hd
  refine ⟨j, hinj, fun a => ?_⟩
  have ha := hj a
  rw [Subtype.dist_eq, dist_eq_norm] at ha
  exact (hbound _).trans_lt ((mul_lt_mul_of_pos_left ha hC).trans_eq
    (mul_div_cancel₀ δ hC.ne'))

end Matrix
