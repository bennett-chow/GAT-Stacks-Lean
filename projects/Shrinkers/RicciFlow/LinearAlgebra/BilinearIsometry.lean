/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Linear maps preserving positive definite bilinear forms

- `RicciFlow.Geometry.exists_continuousLinearMap_inner_eq_of_inner_eq`: a map between the unit
  spheres of two positive definite bilinear forms that preserves their values extends to a
  linear map preserving the forms.
- `RicciFlow.Geometry.isInvertible_of_injective_of_finrank_eq`: an injective continuous linear map
  between finite-dimensional spaces of equal dimension is invertible.

Moved without change of name or statement from `RicciFlow.Bamler.Spacetime.MyersSteenrodLocal`,
which imports this module.
-/

namespace RicciFlow.Geometry

section LinearAlgebra

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **A map of unit spheres preserving inner products extends to a linear isometry.** Let `G`,
`B` be positive definite bilinear forms on `V`, `W`. If `Ψ : V → W`
satisfies `B(Ψ v, Ψ w) = G(v, w)` for all `G`-unit vectors `v`, `w`, then there is a linear map
`A` with `B(A x, A y) = G(x, y)` for all `x`, `y` and `A v = Ψ v` on `G`-unit vectors. -/
theorem exists_continuousLinearMap_inner_eq_of_inner_eq (G : V →L[ℝ] V →L[ℝ] ℝ)
    (B : W →L[ℝ] W →L[ℝ] ℝ)
    (hGpos : ∀ x, x ≠ 0 → 0 < G x x) (hBpos : ∀ x, x ≠ 0 → 0 < B x x) (Ψ : V → W)
    (hΨ : ∀ v w, G v v = 1 → G w w = 1 → B (Ψ v) (Ψ w) = G v w) :
    ∃ A : V →L[ℝ] W, (∀ x y, B (A x) (A y) = G x y) ∧ ∀ v, G v v = 1 → A v = Ψ v := by
  classical
  set n : V → ℝ := fun x => Real.sqrt (G x x) with hn
  have hn0 : ∀ x, x ≠ 0 → 0 < n x := fun x hx => Real.sqrt_pos.2 (hGpos x hx)
  have hnsq : ∀ x, n x * n x = G x x := fun x => by
    by_cases hx : x = 0
    · simp [hn, hx]
    · exact Real.mul_self_sqrt (hGpos x hx).le
  have hunit : ∀ x, x ≠ 0 → G ((n x)⁻¹ • x) ((n x)⁻¹ • x) = 1 := fun x hx => by
    have h1 := hn0 x hx
    simp only [map_smul, smul_apply, smul_eq_mul, ← hnsq x]
    field_simp
  set A₀ : V → W := fun x => if x = 0 then 0 else n x • Ψ ((n x)⁻¹ • x) with hA₀
  have hA₀inner : ∀ x y, B (A₀ x) (A₀ y) = G x y := by
    intro x y
    by_cases hx : x = 0
    · simp [hA₀, hx]
    by_cases hy : y = 0
    · simp [hA₀, hy]
    have h := hΨ _ _ (hunit x hx) (hunit y hy)
    simp only [map_smul, smul_apply, smul_eq_mul] at h
    simp only [hA₀, hx, hy, ite_false, map_smul, smul_apply, smul_eq_mul, h]
    have h1 := (hn0 x hx).ne'
    have h2 := (hn0 y hy).ne'
    field_simp
  have heq : ∀ z : W, B z z = 0 → z = 0 := fun z hz => by
    by_contra hne
    exact (hBpos z hne).ne' hz
  have hadd : ∀ x y, A₀ (x + y) = A₀ x + A₀ y := by
    intro x y
    have hz : B (A₀ (x + y) - A₀ x - A₀ y) (A₀ (x + y) - A₀ x - A₀ y) = 0 := by
      simp only [map_sub, sub_apply, hA₀inner, map_add,
        add_apply]
      ring
    have := heq _ hz
    rw [sub_sub, sub_eq_zero] at this
    exact this
  have hsmul : ∀ (c : ℝ) x, A₀ (c • x) = c • A₀ x := by
    intro c x
    have hz : B (A₀ (c • x) - c • A₀ x) (A₀ (c • x) - c • A₀ x) = 0 := by
      simp only [map_sub, map_smul, sub_apply, smul_apply,
        smul_eq_mul, hA₀inner]
      ring
    exact sub_eq_zero.1 (heq _ hz)
  let A₁ : V →ₗ[ℝ] W :=
    { toFun := A₀
      map_add' := hadd
      map_smul' := hsmul }
  refine ⟨LinearMap.toContinuousLinearMap A₁, hA₀inner, fun v hv => ?_⟩
  have hv0 : v ≠ 0 := by
    rintro rfl
    simp at hv
  have hnv : n v = 1 := by simp [hn, hv]
  change A₀ v = Ψ v
  simp [hA₀, hv0, hnv]

/-- An injective continuous linear map between finite-dimensional spaces of equal dimension is
invertible. -/
theorem isInvertible_of_injective_of_finrank_eq [FiniteDimensional ℝ W]
    (hrank : Module.finrank ℝ V = Module.finrank ℝ W) {T : V →L[ℝ] W}
    (hT : Function.Injective T) : T.IsInvertible := by
  have hsurj : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank (f := (T : V →ₗ[ℝ] W))).1 hT
  exact ⟨(LinearEquiv.ofBijective (T : V →ₗ[ℝ] W) ⟨hT, hsurj⟩).toContinuousLinearEquiv, rfl⟩

end LinearAlgebra

end RicciFlow.Geometry
