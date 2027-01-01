/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.RingTheory.Localization.Integer
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscProjBranch

/-! # A common denominator with an extra principal factor -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace DifferentialGeometry.PDE.RicciFlow

universe u
variable {M X : Scheme.{u}}

/-- Clear a normalized family on one principal open using one
common power and one extra factor. Record both the direction on
the open and vanishing of all entries off it. -/
def nativeDiscClearRowContract (X : Scheme.{u}) : Prop :=
  ∀ (U : X.Opens), IsAffineOpen U → ∀ (d : Γ(X, U))
    {ι : Type*} [Finite ι] (k : ι) (z : ι → Γ(X, X.basicOpen d)), z k = 1 →
    ∃ (n : ℕ) (c : ι → Γ(X, U)),
      c k = d ^ (n + 1) ∧ (∀ j, d ∣ c j) ∧
      X.basicOpen (c k) = X.basicOpen d ∧
      (∀ j, X.basicOpen (c j) ≤ X.basicOpen d) ∧
      ∀ j, algebraMap Γ(X, U) Γ(X, X.basicOpen d) (c j) =
        algebraMap Γ(X, U) Γ(X, X.basicOpen d) (c k) * z j

/-- Choose the normalized numerator explicitly. The extra
factor gives the required containment without assuming the
localization map is injective. -/
theorem native_disc_clear_row (X : Scheme.{u}) : nativeDiscClearRowContract X := by
  classical
  intro U hU d ι _ k z hz
  have := hU.isLocalization_basicOpen d
  let f := algebraMap Γ(X, U) Γ(X, X.basicOpen d)
  obtain ⟨⟨_, n, rfl⟩, hm⟩ :=
    IsLocalization.exist_integer_multiples_of_finite (Submonoid.powers d) z
  have h (j) : ∃ b, f b = f (d ^ n) * z j := by
    obtain ⟨b, hb⟩ := hm j
    exact ⟨b, hb.trans (Algebra.smul_def _ _)⟩
  choose b hb using h
  let c := fun j => d * (if j = k then d ^ n else b j)
  have hk : c k = d ^ (n + 1) := by simp [c, pow_succ']
  refine ⟨n, c, hk, fun j => dvd_mul_right _ _, ?_, ?_, ?_⟩
  · rw [hk, X.basicOpen_pow _ (Nat.succ_pos n)]
  · intro j
    unfold c
    rw [Scheme.basicOpen_mul]
    exact inf_le_left
  · intro j
    change f (c j) = f (c k) * z j
    by_cases hj : j = k
    · rw [hj, hz, mul_one]
    rw [hk, pow_succ']
    unfold c
    rw [ite_eq_right hj, map_mul, hb, map_mul, mul_assoc]

end DifferentialGeometry.PDE.RicciFlow
end
