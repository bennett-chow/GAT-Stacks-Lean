/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Basic.Real.Basic
/-! # Basis independence of bilinear diagonal sums

The reference bilinear metric is symmetric. The traced form need not be positive
or symmetric; no change of norm or inner-product instance is required.
-/
set_option autoImplicit false
open scoped BigOperators
namespace LinearMap.BilinForm
variable {V ι κ : Type*} [AddCommGroup V] [Module ℝ V]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
omit [Fintype ι] in
/-- Coordinates in a basis orthonormal for a bilinear metric are metric pairings. -/
theorem apply_basis_eq_repr [Finite ι] (P : LinearMap.BilinForm ℝ V) (b : Module.Basis ι ℝ V)
    (hb : ∀ i j, P (b i) (b j) = if i = j then 1 else 0) (v : V) (i : ι) :
    P (b i) v = b.repr v i := by
  let : Fintype ι := Fintype.ofFinite ι
  calc
    P (b i) v = P (b i) (∑ j, b.repr v j • b j) :=
      congrArg (P (b i)) (b.sum_repr v).symm
    _ = b.repr v i := by
      simp only [map_sum, map_smul, smul_eq_mul, hb]
      simp
/-- Diagonal sums of any bilinear form are independent of the orthonormal basis.
Only the reference metric is symmetric; the form being traced is unrestricted. -/
theorem sum_diag_eq_of_orthonormal_bases (P C : LinearMap.BilinForm ℝ V)
    (hP : P.IsSymm) (b : Module.Basis ι ℝ V) (c : Module.Basis κ ℝ V)
    (hb : ∀ i j, P (b i) (b j) = if i = j then 1 else 0)
    (hc : ∀ i j, P (c i) (c j) = if i = j then 1 else 0) :
    (∑ i, C (b i) (b i)) = ∑ j, C (c j) (c j) := by
  have hcoord (i : ι) (j : κ) : b.repr (c j) i = c.repr (b i) j := by
    rw [← P.apply_basis_eq_repr b hb, ← P.apply_basis_eq_repr c hc]
    exact hP.eq _ _
  symm
  calc
    (∑ j, C (c j) (c j)) = ∑ j, ∑ i, b.repr (c j) i * C (b i) (c j) := by
      apply Finset.sum_congr rfl
      intro j _
      calc
        C (c j) (c j) = C (∑ i, b.repr (c j) i • b i) (c j) :=
          congrArg (fun v => C v (c j)) (b.sum_repr (c j)).symm
        _ = _ := by
          simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    _ = ∑ i, ∑ j, c.repr (b i) j * C (b i) (c j) := by
      simp_rw [hcoord]
      exact Finset.sum_comm
    _ = ∑ i, C (b i) (b i) := by
      apply Finset.sum_congr rfl
      intro i _
      calc
        _ = C (b i) (∑ j, c.repr (b i) j • c j) := by
          simp only [map_sum, map_smul, smul_eq_mul]
        _ = C (b i) (b i) := congrArg (C (b i)) (c.sum_repr (b i))
end LinearMap.BilinForm
