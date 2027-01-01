/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.InnerProductSpace.QuantitativeIndependence
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Orthonormal combinations with bounded coefficients

Quantitative Gram--Schmidt extension for bounded separated families.
The coefficient bound is independent of the number of input vectors.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators InnerProductSpace
open Set Module

namespace Orthonormal

/-- Extend an orthonormal family of bounded linear combinations by one
more such combination. The packing hypothesis supplies a quantitatively
nonzero orthogonal component, so normalization keeps all coefficients
bounded independently of the number of input vectors. -/
theorem exists_bounded_extension_of_separated
    {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype ι]
    {m : ℕ} {v : ι → V} {a : Fin m → ι → ℝ} {A ℓ B : ℝ}
    (ha : Orthonormal ℝ (fun l => ∑ i, a l i • v i))
    (hA : 0 < A) (hℓ : 0 < ℓ)
    (hv : ∀ i, ‖v i‖ ≤ A) (hsep : Pairwise (fun i j => ℓ ≤ dist (v i) (v j)))
    (hab : ∀ l i, |a l i| ≤ B)
    (hcard : Nat.ceil ((16 * A / ℓ + 1) ^ m) < Fintype.card ι) :
    ∃ c : ι → ℝ,
      Orthonormal ℝ (Matrix.vecCons (∑ i, c i • v i) (fun l => ∑ i, a l i • v i)) ∧
      ∀ i, |c i| ≤ (4 / ℓ) * (1 + m * A * B) := by
  classical
  let u : Fin m → V := fun l => ∑ i, a l i • v i
  let W : Submodule ℝ V := Submodule.span ℝ (range u)
  let : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (finite_range u)
  have hdim : Module.finrank ℝ W = m := by
    simpa only [Fintype.card_fin] using finrank_span_eq_card ha.linearIndependent
  obtain ⟨i, hi⟩ := W.exists_norm_sub_projection_ge_of_card_lt hA hℓ hv hsep
    (by simpa only [hdim] using hcard)
  let z := v i - W.starProjection (v i)
  have hz : ℓ / 4 ≤ ‖z‖ := hi
  have hzpos : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hz
  let b : OrthonormalBasis (Fin m) ℝ W :=
    (Basis.span ha.linearIndependent).toOrthonormalBasis (by
      change Orthonormal ℝ (fun l => Basis.span ha.linearIndependent l)
      simpa only [Basis.span_apply] using orthonormal_span ha)
  have hb (l : Fin m) : (b l : V) = u l := by
    simp only [b, Basis.coe_toOrthonormalBasis, Basis.coe_span_apply]
    rfl
  have hproj : W.starProjection (v i) = ∑ l, ⟪u l, v i⟫_ℝ • u l := by
    have hh := congrArg (fun w : W => (w : V)) (b.orthogonalProjectionOnto_apply_eq_sum (v i))
    simpa only [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.coe_sum,
      Submodule.coe_smul, hb] using hh
  let c : ι → ℝ := fun j => ‖z‖⁻¹ * ((if j = i then 1 else 0) - ∑ l, ⟪u l, v i⟫_ℝ * a l j)
  have hc : (∑ j, c j • v j) = ‖z‖⁻¹ • z := by
    dsimp only [c, z]
    rw [hproj]
    simp only [mul_smul, sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum,
      Finset.sum_smul]
    congr 1
    simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    congr 1
    rw [Finset.sum_comm]
    simp only [← Finset.smul_sum, u]
  refine ⟨c, ?_, ?_⟩
  · rw [hc, orthonormal_vecCons_iff]
    refine ⟨?_, ?_, ha⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hzpos), inv_mul_cancel₀ hzpos.ne']
    · intro l
      change ⟪‖z‖⁻¹ • z, u l⟫_ℝ = 0
      rw [real_inner_smul_left]
      have ho : ⟪z, u l⟫_ℝ = 0 := W.starProjection_inner_eq_zero (v i) (u l)
        (Submodule.subset_span (mem_range_self l))
      rw [ho, mul_zero]
  · intro j
    have hinner (l : Fin m) : |⟪u l, v i⟫_ℝ| ≤ A := by
      exact (abs_real_inner_le_norm _ _).trans
        (by simpa only [u, ha.norm_eq_one l, one_mul] using hv i)
    have hsum : |∑ l, ⟪u l, v i⟫_ℝ * a l j| ≤ m * A * B := by
      calc
        _ ≤ ∑ l, |⟪u l, v i⟫_ℝ * a l j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _l : Fin m, A * B := by
          gcongr with l
          rw [abs_mul]
          exact mul_le_mul (hinner l) (hab l j) (abs_nonneg _) hA.le
        _ = _ := by simp [mul_assoc]
    have hdiff : |(if j = i then (1 : ℝ) else 0) - ∑ l, ⟪u l, v i⟫_ℝ * a l j| ≤
        1 + m * A * B := by
      refine (abs_sub _ _).trans (add_le_add ?_ hsum)
      split_ifs <;> norm_num
    have hinv : ‖z‖⁻¹ ≤ 4 / ℓ := by
      rw [inv_le_iff_one_le_mul₀ hzpos, div_mul_eq_mul_div]
      exact (le_div_iff₀ hℓ).mpr (by linarith only [hz])
    dsimp only [c]
    rw [abs_mul, abs_of_pos (inv_pos.mpr hzpos)]
    exact mul_le_mul hinv hdiff (abs_nonneg _) (by positivity)

end Orthonormal
