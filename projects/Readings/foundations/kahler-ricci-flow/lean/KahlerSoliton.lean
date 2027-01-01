/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.InnerProductSpace.Symmetric

/-! # Two infinitesimal symmetries of a gradient Kähler–Ricci soliton

At a point, `A` represents the covariant derivative of the gradient, and `J` the
orthogonal complex structure. The book identifies the commutator with the
Lie derivative of J and the symmetric pairing with the Lie derivative of g.
-/

namespace RicciFlow.Geometry.KahlerSoliton

/-- The soliton equation and invariance of the metric and Ricci tensor force the
raised Hessian to commute with the complex structure. -/
-- BEGIN READER hessian_commutes
theorem hessian_commutes {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (J A : E →ₗ[ℝ] E) (Ric : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (c : ℝ)
    (hJ : ∀ u, J (J u) = -u)
    (horth : ∀ u v, inner ℝ (J u) (J v) = inner ℝ u v)
    (hRic : ∀ u v, Ric (J u) (J v) = Ric u v)
    (hsol : ∀ u v, Ric u v + inner ℝ (A u) v = c * inner ℝ u v)
    (u : E) : A (J u) = J (A u) := by
  have heq (v : E) : inner ℝ (A (J u)) (J v) = inner ℝ (J (A u)) (J v) := by
    have h := hsol (J u) (J v)
    rw [hRic, horth, ← hsol] at h
    rw [horth]
    exact add_left_cancel h
  apply ext_inner_right ℝ
  intro v
  have h := heq (-J v)
  rw [map_neg, hJ, neg_neg] at h
  exact h
-- END READER hessian_commutes

/-- For any symmetric endomorphism, the two terms of the Killing equation
pair the commutator with the second vector. -/
-- BEGIN READER rotated_pairing
theorem rotated_pairing {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (J A : E →ₗ[ℝ] E) (hA : A.IsSymmetric)
    (hJ : ∀ u, J (J u) = -u)
    (horth : ∀ u v, inner ℝ (J u) (J v) = inner ℝ u v)
    (u v : E) :
    inner ℝ (J (A u)) v + inner ℝ u (J (A v)) =
      inner ℝ (J (A u) - A (J u)) v := by
  have h := horth (J u) (A v)
  rw [hJ, inner_neg_left, ← hA] at h
  rw [inner_sub_left, ← h, sub_neg_eq_add]
-- END READER rotated_pairing

/-- The rotated endomorphism is skew exactly when the original symmetric
endomorphism is complex linear. -/
-- BEGIN READER rotated_skew_iff
theorem rotated_skew_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (J A : E →ₗ[ℝ] E) (hA : A.IsSymmetric)
    (hJ : ∀ u, J (J u) = -u)
    (horth : ∀ u v, inner ℝ (J u) (J v) = inner ℝ u v) :
    (∀ u v, inner ℝ (J (A u)) v + inner ℝ u (J (A v)) = 0) ↔
      ∀ u, A (J u) = J (A u) := by
  constructor
  · intro h u
    apply ext_inner_right ℝ
    intro v
    have heq := h u v
    rw [rotated_pairing J A hA hJ horth, inner_sub_left, sub_eq_zero] at heq
    exact heq.symm
  · intro h u v
    rw [rotated_pairing J A hA hJ horth, h, sub_self, inner_zero_left]
-- END READER rotated_skew_iff

end RicciFlow.Geometry.KahlerSoliton
