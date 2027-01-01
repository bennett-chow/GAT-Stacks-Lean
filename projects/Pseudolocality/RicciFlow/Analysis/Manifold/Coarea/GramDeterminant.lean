/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Tensor.BilinearForm
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-! # The exact Gram determinant identity in submersion coordinates -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Matrix
namespace RicciFlow.Analysis.Manifold.Coarea

/-- If z is metric-dual to the first coordinate covector, deleting the first
row and column of the Gram matrix multiplies its determinant by B(z,z).
This is the algebraic Jacobian identity behind scalar coarea. -/
theorem gram_det_mul_dual_norm_sq {V : Type*} [AddCommGroup V] [Module ℝ V]
    {n : ℕ} (B : LinearMap.BilinForm ℝ V) (b : Module.Basis (Fin (n + 1)) ℝ V)
    (z : V) (hhead : B z (b 0) = 1) (htail : ∀ i : Fin n, B z (b i.succ) = 0)
    (hne : B z z ≠ 0) :
    (Matrix.of fun i j => B (b i) (b j)).det * B z z =
      (Matrix.of fun i j : Fin n => B (b i.succ) (b j.succ)).det := by
  have hcoeff : b.repr z 0 = B z z := by
    calc
      b.repr z 0 = B z (∑ i, b.repr z i • b i) := by
        rw [map_sum, Fin.sum_univ_succ]
        simp only [map_smul, smul_eq_mul, hhead, htail, mul_one, mul_zero,
          Finset.sum_const_zero, add_zero]
      _ = B z z := congrArg (B z) (b.sum_repr z)
  have hz : z = B z z • b 0 + ∑ i : Fin n, b.repr z i.succ • b i.succ := by
    rw [← hcoeff]
    symm
    simpa only [Fin.sum_univ_succ] using b.sum_repr z
  let c : Fin n → ℝ := fun i => -(b.repr z i.succ / B z z)
  have hv : (∑ i : Fin n, c i • b i.succ) - b 0 = -(B z z)⁻¹ • z := by
    conv_rhs => arg 2; rw [hz]
    rw [smul_add, Finset.smul_sum]
    have hscale : -(B z z)⁻¹ • (B z z • b 0) = -b 0 := by
      rw [smul_smul]
      simp [hne]
    rw [hscale]
    have hsum : (∑ i : Fin n, c i • b i.succ) =
        ∑ i : Fin n, -(B z z)⁻¹ • (b.repr z i.succ • b i.succ) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_smul]
      congr 1
      dsimp [c]
      ring
    rw [hsum]
    module
  have hd := B.det_gram_cons_eq_mul_of_orthogonal (b 0) (fun i : Fin n => b i.succ) c
    (by intro i; rw [hv]; simp only [map_smul, LinearMap.smul_apply, htail, smul_zero])
  have hb : Fin.cons (α := fun _ => V) (b 0) (fun i : Fin n => b i.succ) = b := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  rw [hb, hv] at hd
  have hnorm : B (-(B z z)⁻¹ • z) (-(B z z)⁻¹ • z) = (B z z)⁻¹ := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    field_simp
  rw [hnorm] at hd
  rw [hd]
  field_simp

/-- The corresponding positive square-root density law, with exact coefficient
one. The metric norm of the level covector supplies the coarea factor. -/
theorem sqrt_gram_det_mul_dual_norm {V : Type*} [AddCommGroup V] [Module ℝ V]
    {n : ℕ} (B : LinearMap.BilinForm ℝ V) (b : Module.Basis (Fin (n + 1)) ℝ V)
    (z : V) (hhead : B z (b 0) = 1) (htail : ∀ i : Fin n, B z (b i.succ) = 0)
    (hpos : 0 < B z z)
    (htdet : 0 ≤ (Matrix.of fun i j : Fin n => B (b i.succ) (b j.succ)).det) :
    Real.sqrt (Matrix.of fun i j => B (b i) (b j)).det * Real.sqrt (B z z) =
      Real.sqrt (Matrix.of fun i j : Fin n => B (b i.succ) (b j.succ)).det := by
  have he := gram_det_mul_dual_norm_sq B b z hhead htail hpos.ne'
  have hfull : 0 ≤ (Matrix.of fun i j => B (b i) (b j)).det := by
    apply nonneg_of_mul_nonneg_left (he.symm ▸ htdet) hpos
  rw [← Real.sqrt_mul hfull, he]

/-- Any Gram matrix of a nonnegative symmetric real bilinear form is positive
semidefinite, without choosing a different metric structure on the vector space. -/
theorem posSemidef_bilin_gram {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [Finite ι] (B : LinearMap.BilinForm ℝ V)
    (hB : ∀ v w, B v w = B w v) (hpos : ∀ v, 0 ≤ B v v) (v : ι → V) :
    (Matrix.of fun i j => B (v i) (v j)).PosSemidef := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · apply Matrix.IsHermitian.ext
    intro i j
    simpa only [Matrix.of_apply, star_trivial] using hB (v j) (v i)
  · intro c
    have he : star c ⬝ᵥ (Matrix.of fun i j => B (v i) (v j)) *ᵥ c =
        B (∑ i, c i • v i) (∑ i, c i • v i) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
        map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [hB (v j) (v i)]
      ring
    rw [he]
    exact hpos _

end RicciFlow.Analysis.Manifold.Coarea
