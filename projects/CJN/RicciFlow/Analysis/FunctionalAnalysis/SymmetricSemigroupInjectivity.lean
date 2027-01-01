/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.Semigroup.BoundedC0Semigroup
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Injectivity of symmetric strongly continuous semigroups

A symmetric real Hilbert-space C0 semigroup has injective nonnegative-time operators.
Successive time halving turns a kernel vector into one annihilated at times tending
to zero, where strong continuity identifies it with zero.
-/
noncomputable section
open Set Filter
open scoped Topology
namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear.BoundedC0Semigroup
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem injective_of_symmetric (S : BoundedC0Semigroup E)
    (hself : ∀ s, 0 ≤ s → ∀ u v : E, inner ℝ (S s u) v = inner ℝ u (S s v))
    (t : ℝ) (ht : 0 ≤ t) : Function.Injective (S t) := by
  have hzero (u : E) (hu : S t u = 0) : u = 0 := by
    let τ : ℕ → ℝ := fun n => t * (1 / 2 : ℝ) ^ n
    have hτ (n : ℕ) : 0 ≤ τ n := by dsimp [τ]; positivity
    have hz : ∀ n, S (τ n) u = 0 := by
      intro n
      induction n with
      | zero => simpa only [τ, pow_zero, mul_one] using hu
      | succ n ih =>
        have hsum : τ (n + 1) + τ (n + 1) = τ n := by
          simp only [τ, pow_succ]
          ring
        have hs : S (τ (n + 1)) (S (τ (n + 1)) u) = S (τ n) u := by
          have h := congrArg (fun T => T u)
            (S.apply_add (τ (n + 1)) (τ (n + 1)) (hτ _) (hτ _))
          change S (τ (n + 1) + τ (n + 1)) u = S (τ (n + 1)) (S (τ (n + 1)) u) at h
          rw [hsum] at h
          exact h.symm
        apply (inner_self_eq_zero (𝕜 := ℝ)).mp
        rw [hself (τ (n + 1)) (hτ _), hs, ih, inner_zero_right]
    have hlim : Tendsto τ atTop (𝓝 (0 : ℝ)) := by
      have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul t
      simpa only [mul_zero] using h
    have hwithin : Tendsto τ atTop (𝓝[Ici 0] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall hτ⟩
    have hS := ((S.continuousOn_apply u) 0 (by simp)).tendsto.comp hwithin
    have heq : S 0 u = 0 :=
      tendsto_nhds_unique (hS.congr' (Eventually.of_forall hz)) tendsto_const_nhds
    simpa only [S.apply_zero, ContinuousLinearMap.id_apply] using heq
  intro u v h
  apply sub_eq_zero.mp
  apply hzero (u - v)
  rw [map_sub, h, sub_self]
end DifferentialGeometry.Analysis.Parabolic.QuasiLinear.BoundedC0Semigroup
