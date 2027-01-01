/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.CompactEllipticity
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-! # Uniform ellipticity near a positive definite compact matrix limit -/
set_option autoImplicit false
noncomputable section
open Set Filter Matrix Metric
open scoped Topology
namespace RicciFlow.Analysis.Matrix
variable {ι X : Type*} [Fintype ι]

/-- An entrywise matrix bound controls its actual quadratic form in the
Euclidean norm, with a dimension-dependent explicit constant. -/
theorem abs_quadratic_le_of_entry_bound (A : Matrix ι ι ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ i j, |A i j| ≤ C) (v : EuclideanSpace ℝ ι) :
    |(v : ι → ℝ) ⬝ᵥ A *ᵥ v| ≤ (Fintype.card ι : ℝ) ^ 2 * C * ‖v‖ ^ 2 := by
  classical
  simp only [dotProduct, mulVec, Finset.mul_sum, ← mul_assoc]
  calc
    |∑ i, ∑ j, v i * A i j * v j| ≤ ∑ i, ∑ j, |v i * A i j * v j| := by
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _))
    _ ≤ ∑ _i : ι, ∑ _j : ι, ‖v‖ * C * ‖v‖ := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul, abs_mul]
      have hi : |v i| ≤ ‖v‖ := PiLp.norm_apply_le v i
      have hj : |v j| ≤ ‖v‖ := PiLp.norm_apply_le v j
      exact mul_le_mul (mul_le_mul hi (hA i j) (abs_nonneg _) (norm_nonneg _)) hj
        (abs_nonneg _) (mul_nonneg (norm_nonneg _) hC)
    _ = _ := by simp; ring

/-- Uniform entrywise convergence to a continuous positive definite compact
matrix family supplies one strictly positive eventual ellipticity constant.
No positive definiteness assumption on the approximating matrices is needed. -/
theorem exists_eventual_uniform_quadratic_lower_bound [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) (A : ℕ → X → Matrix ι ι ℝ)
    (B : X → Matrix ι ι ℝ)
    (hB : ∀ i j, ContinuousOn (fun x => B x i j) K)
    (hpos : ∀ x ∈ K, (B x).PosDef)
    (hconv : ∀ i j, TendstoUniformlyOn (fun n x => A n x i j) (fun x => B x i j) atTop K) :
    ∃ ell : ℝ, 0 < ell ∧ ∀ᶠ n in atTop, ∀ x ∈ K, ∀ v : EuclideanSpace ℝ ι,
      ell * ‖v‖ ^ 2 ≤ (v : ι → ℝ) ⬝ᵥ A n x *ᵥ v := by
  obtain ⟨c, hc, hbound⟩ :=
    DifferentialGeometry.Analysis.Schauder.exists_uniform_matrix_quadratic_lower_bound hK B hB hpos
  let δ : ℝ := (c / 2) / ((Fintype.card ι : ℝ) ^ 2 + 1)
  have hden : 0 < (Fintype.card ι : ℝ) ^ 2 + 1 := by positivity
  have hδ : 0 < δ := div_pos (half_pos hc) hden
  have hcoeff : (Fintype.card ι : ℝ) ^ 2 * δ ≤ c / 2 := by
    have heq : δ * ((Fintype.card ι : ℝ) ^ 2 + 1) = c / 2 := div_mul_cancel₀ _ hden.ne'
    nlinarith
  have hevent : ∀ᶠ n in atTop, ∀ i j x, x ∈ K → |A n x i j - B x i j| ≤ δ := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hconv i j) δ hδ] with n hn
    intro x hx
    simpa only [Real.dist_eq, abs_sub_comm] using (hn x hx).le
  refine ⟨c / 2, half_pos hc, hevent.mono ?_⟩
  intro n hn x hx v
  have he := abs_quadratic_le_of_entry_bound (A n x - B x) hδ.le
    (fun i j => hn i j x hx) v
  rw [Matrix.sub_mulVec, dotProduct_sub] at he
  have hb : c * ‖v‖ ^ 2 ≤ (v : ι → ℝ) ⬝ᵥ B x *ᵥ v := by
    simpa only [Pi.star_apply, star_trivial] using hbound x hx v
  have herr := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ‖v‖)
  have habs := (abs_le.mp he).1
  nlinarith

/-- The same eventual ellipticity constant in the coordinate-sum form used
by the parabolic Bernstein estimates. Empty finite coordinate sets are allowed. -/
theorem exists_eventual_uniform_coordinate_ellipticity [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) (A : ℕ → X → Matrix ι ι ℝ)
    (B : X → Matrix ι ι ℝ)
    (hB : ∀ i j, ContinuousOn (fun x => B x i j) K)
    (hpos : ∀ x ∈ K, (B x).PosDef)
    (hconv : ∀ i j, TendstoUniformlyOn (fun n x => A n x i j) (fun x => B x i j) atTop K) :
    ∃ ell : ℝ, 0 < ell ∧ ∀ᶠ n in atTop, ∀ x ∈ K, ∀ z : ι → ℝ,
      ell * (∑ i, z i ^ 2) ≤ ∑ i, ∑ j, A n x i j * z i * z j := by
  obtain ⟨ell, hell, hbound⟩ := exists_eventual_uniform_quadratic_lower_bound hK A B hB hpos hconv
  refine ⟨ell, hell, hbound.mono ?_⟩
  intro n hn x hx z
  have h := hn x hx (WithLp.toLp 2 z)
  simpa only [EuclideanSpace.real_norm_sq_eq, WithLp.toLp_ofLp, dotProduct, mulVec,
    Finset.mul_sum, ← mul_assoc, mul_comm (z _) (A n x _ _)] using h

end RicciFlow.Analysis.Matrix
