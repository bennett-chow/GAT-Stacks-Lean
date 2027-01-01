/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.MovingMass.Helpers.DenseCoreExtension
import Mathlib.Topology.DenseEmbedding
import Mathlib.Analysis.InnerProductSpace.Continuous

/-! SOURCE proof bodies for extending produced core identities and estimates. They are
helper inputs only; the geometric headline continues to require their derivation. -/
noncomputable section
open Filter Set
open scoped Topology
namespace Pro.MovingMass
variable {C W : Type*} [AddCommGroup C] [Module ℝ C]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- A bound on the actual dense core controls the operator norm. -/
theorem opNorm_le_of_core (e : C →ₗ[ℝ] W) (he : DenseRange e)
    (A : W →L[ℝ] W) (K : ℝ) (hK : 0 ≤ K)
    (hcore : ∀ c, ‖A (e c)‖ ≤ K * ‖e c‖) : ‖A‖ ≤ K := by
  apply A.opNorm_le_bound hK
  intro w
  refine he.induction_on w ?_ ?_
  · exact isClosed_le (A.continuous.norm) (continuous_const.mul continuous_norm)
  · exact hcore

/-- Symmetry is inherited from the actual physical core pairing. -/
theorem symmetric_of_core (e : C →ₗ[ℝ] W) (he : DenseRange e)
    (A : W →L[ℝ] W)
    (hcore : ∀ c d, inner ℝ (A (e c)) (e d) = inner ℝ (e c) (A (e d))) :
    ∀ f g, inner ℝ (A f) g = inner ℝ f (A g) := by
  intro f
  refine he.induction_on f ?_ ?_
  · rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro g
    exact isClosed_eq (A.continuous.inner continuous_const)
      (continuous_id.inner continuous_const)
  · intro c g
    refine he.induction_on g ?_ ?_
    · exact isClosed_eq (continuous_const.inner continuous_id)
        (continuous_const.inner A.continuous)
    · exact hcore c

/-- Coercivity on the whole native completion is derived from the same physical core. -/
theorem coercive_of_core (e : C →ₗ[ℝ] W) (he : DenseRange e)
    (A : W →L[ℝ] W) (k : ℝ)
    (hcore : ∀ c, k * ‖e c‖ ^ 2 ≤ inner ℝ (A (e c)) (e c)) :
    ∀ f, k * ‖f‖ ^ 2 ≤ inner ℝ (A f) f := by
  intro f
  refine he.induction_on f ?_ ?_
  · exact isClosed_le (continuous_const.mul (continuous_norm.pow 2))
      (A.continuous.inner continuous_id)
  · exact hcore

/-- The spatially uniform core remainder yields an operator-norm remainder. This is
the needed bridge from compact chart estimates to time differentiability on L². -/
theorem operator_remainder_of_core (e : C →ₗ[ℝ] W) (he : DenseRange e)
    (A : ℝ → W →L[ℝ] W) (dA : W →L[ℝ] W) (t q ε : ℝ) (hε : 0 ≤ ε)
    (hcore : ∀ c,
      ‖A q (e c) - A t (e c) - (q - t) • dA (e c)‖ ≤ ε * |q - t| * ‖e c‖) :
    ‖A q - A t - (q - t) • dA‖ ≤ ε * |q - t| := by
  apply opNorm_le_of_core e he _ _ (mul_nonneg hε (abs_nonneg _))
  intro c
  simpa only [sub_apply, smul_apply] using hcore c
end Pro.MovingMass
