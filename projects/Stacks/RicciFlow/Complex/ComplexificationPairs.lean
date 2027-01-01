/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
-/
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# The complexification as pairs of real vectors

Source: DG Stacks, *Complex Geometry · Why complexify the tangent bundle?*
(`complex-geometry/foundations/complexification.html`, `#real-directions`, `#complexification`,
`#tensor-product-pairs`).

For a real vector space `V`, the complexification is `V_ℂ = V ⊗_ℝ ℂ`; we write it `ℂ ⊗[ℝ] V`, the
Mathlib convention, in which `ℂ` acts on the left factor. The page writes `u + iv` for
`u ⊗ 1 + v ⊗ i` and proves that every element has exactly one such expression: the map
`c ⊗ X ↦ (Re c • X, Im c • X)` to `V × V` and the map `(u, v) ↦ 1 ⊗ u + i ⊗ v` back are inverse.
Then the scalar `i` acts on pairs by `(u, v) ↦ (-v, u)`, and the extension `J ⊗ 1` of a real
endomorphism `J` acts by `(u, v) ↦ (Ju, Jv)`. These two actions commute, and when `V ≠ 0` they
are different maps. (That `(J ⊗ 1)² = -1` when `J² = -1` is not repeated here; it is
`baseChange_sq` in the linear complex-structure module proposed separately for `types.html`.)

* `real_direction_conj`: the algebraic step of `#real-directions`: `a - ib = 0` only when
  `a = b = 0`. (That a real direction `a ∂_x + b ∂_y` sends `z̄` to `a - ib` is not formalized.)
* `toPair_tmul`, `ofPair_toPair`, `toPair_ofPair`: the two maps and their inverse property.
* `toPair_I_smul`: `i` acts by `(u, v) ↦ (-v, u)`.
* `toPair_baseChange`: `J ⊗ 1` acts by `(u, v) ↦ (Ju, Jv)`.
* `baseChange_I_smul`: the two actions commute.
* `exists_I_smul_ne_baseChange`: if `J² = -1` and `V ≠ 0`, some `w` has `i w ≠ (J ⊗ 1) w`
  (`w = 1 ⊗ u` with `u ≠ 0`: `i` gives the pair `(0, u)`, `J ⊗ 1` gives `(Ju, 0)`). The proof does
  not use `J² = -1`; the hypothesis is kept because it is the page's setting.
-/

namespace RicciFlow.Complex.ComplexificationPairs

open TensorProduct

/-- The real-bilinear map `(c, X) ↦ (Re c • X, Im c • X)`. -/
noncomputable def pairBilin (V : Type*) [AddCommGroup V] [Module ℝ V] :
    ℂ →ₗ[ℝ] V →ₗ[ℝ] V × V :=
  LinearMap.mk₂ ℝ (fun c X => (c.re • X, c.im • X))
    (fun c c' X => by simp [add_smul])
    (fun r c X => by simp [mul_smul])
    (fun c X X' => by simp [smul_add])
    (fun r c X => by simp [smul_comm c.re r X, smul_comm c.im r X])

/-- `c ⊗ X ↦ (Re c • X, Im c • X)`: the components of `u + iv`. -/
noncomputable def toPair (V : Type*) [AddCommGroup V] [Module ℝ V] : ℂ ⊗[ℝ] V →ₗ[ℝ] V × V :=
  TensorProduct.lift (pairBilin V)

/-- `(u, v) ↦ 1 ⊗ u + i ⊗ v`, that is, `u + iv`. -/
noncomputable def ofPair (V : Type*) [AddCommGroup V] [Module ℝ V] : V × V →ₗ[ℝ] ℂ ⊗[ℝ] V :=
  (TensorProduct.mk ℝ ℂ V 1).coprod (TensorProduct.mk ℝ ℂ V Complex.I)

/-- `a - ib = 0` exactly when `a = b = 0`. -/
theorem real_direction_conj :
    ∀ a b : ℝ, ((a : ℂ) - (b : ℂ) * Complex.I = 0 ↔ a = 0 ∧ b = 0) := by
  intro a b
  simp [Complex.ext_iff]

/-- `toPair (c ⊗ X) = (Re c • X, Im c • X)`. -/
theorem toPair_tmul :
    ∀ {V : Type*} [AddCommGroup V] [Module ℝ V] (c : ℂ) (X : V),
      RicciFlow.Complex.ComplexificationPairs.toPair V (c ⊗ₜ[ℝ] X) = (c.re • X, c.im • X) := by
  intro V _ _ c X
  simp only [toPair, pairBilin, TensorProduct.lift.tmul, LinearMap.mk₂_apply]

/-- Every element is `u + iv` for its pair `(u, v)`. -/
theorem ofPair_toPair :
    ∀ {V : Type*} [AddCommGroup V] [Module ℝ V] (w : ℂ ⊗[ℝ] V),
      RicciFlow.Complex.ComplexificationPairs.ofPair V
        (RicciFlow.Complex.ComplexificationPairs.toPair V w) = w := by
  intro V _ _ w
  induction w using TensorProduct.inductionOn with
  | tmul c X =>
    rw [toPair_tmul]
    simp only [ofPair, LinearMap.coprod_apply, TensorProduct.mk_apply]
    rw [← smul_tmul, ← smul_tmul, ← add_tmul]
    congr 1
    simp
  | add x y hx hy => simp [hx, hy]

/-- The pair of `u + iv` is `(u, v)`: the expression is unique. -/
theorem toPair_ofPair :
    ∀ {V : Type*} [AddCommGroup V] [Module ℝ V] (p : V × V),
      RicciFlow.Complex.ComplexificationPairs.toPair V
        (RicciFlow.Complex.ComplexificationPairs.ofPair V p) = p := by
  intro V _ _ p
  obtain ⟨u, v⟩ := p
  simp [ofPair, toPair_tmul]

/-- **Scalar `i` on pairs:** `(u, v) ↦ (-v, u)`. -/
theorem toPair_I_smul :
    ∀ {V : Type*} [AddCommGroup V] [Module ℝ V] (w : ℂ ⊗[ℝ] V),
      RicciFlow.Complex.ComplexificationPairs.toPair V (Complex.I • w) =
        (-(RicciFlow.Complex.ComplexificationPairs.toPair V w).2,
          (RicciFlow.Complex.ComplexificationPairs.toPair V w).1) := by
  intro V _ _ w
  induction w using TensorProduct.inductionOn with
  | tmul c X =>
    rw [smul_tmul', toPair_tmul, toPair_tmul]
    simp [Complex.mul_re, Complex.mul_im, neg_smul]
  | add x y hx hy => simp [hx, hy, add_comm]

/-- **`J ⊗ 1` on pairs:** `(u, v) ↦ (Ju, Jv)`, for any real endomorphism `J`. -/
theorem toPair_baseChange :
    ∀ {V : Type*} [AddCommGroup V] [Module ℝ V] (J : V →ₗ[ℝ] V) (w : ℂ ⊗[ℝ] V),
      RicciFlow.Complex.ComplexificationPairs.toPair V (J.baseChange ℂ w) =
        (J (RicciFlow.Complex.ComplexificationPairs.toPair V w).1,
          J (RicciFlow.Complex.ComplexificationPairs.toPair V w).2) := by
  intro V _ _ J w
  induction w using TensorProduct.inductionOn with
  | tmul c X =>
    rw [LinearMap.baseChange_tmul, toPair_tmul, toPair_tmul]
    simp
  | add x y hx hy => simp [hx, hy]

/-- `J ⊗ 1` commutes with the scalar `i` (it is `ℂ`-linear). -/
theorem baseChange_I_smul :
    ∀ {V : Type*} [AddCommGroup V] [Module ℝ V] (J : V →ₗ[ℝ] V) (w : ℂ ⊗[ℝ] V),
      J.baseChange ℂ (Complex.I • w) = Complex.I • J.baseChange ℂ w := by
  intro V _ _ J w
  exact map_smul (J.baseChange ℂ) Complex.I w

/-- **`i` and `J ⊗ 1` are different maps** when `V ≠ 0`. The hypothesis `J² = -1` is the page's
setting and is not used by the proof. -/
theorem exists_I_smul_ne_baseChange :
    ∀ {V : Type*} [AddCommGroup V] [Module ℝ V] [Nontrivial V] (J : V →ₗ[ℝ] V),
      (∀ u, J (J u) = -u) → ∃ w : ℂ ⊗[ℝ] V, Complex.I • w ≠ J.baseChange ℂ w := by
  intro V _ _ _ J _
  obtain ⟨u, hu⟩ := exists_ne (0 : V)
  refine ⟨1 ⊗ₜ u, fun h => hu ?_⟩
  have := congrArg (toPair V) h
  rw [toPair_I_smul, toPair_baseChange, toPair_tmul] at this
  simpa using congrArg Prod.snd this

end RicciFlow.Complex.ComplexificationPairs
