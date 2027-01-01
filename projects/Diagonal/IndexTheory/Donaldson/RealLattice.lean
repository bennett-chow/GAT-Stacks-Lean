import IndexTheory.Donaldson.IntegralForm
import Mathlib.LinearAlgebra.Matrix.Integer
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.NhdsWithin
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Rat.Star
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact

/-!
# Real positivity from an actual integral lattice

Positivity on integral vectors must be transported to the actual real extension
before applying Euclidean lattice analysis. Rational denominators and density
supply this bridge; real positivity is a conclusion, not an additional input.
-/

namespace IndexTheory.Donaldson

open Matrix Module
open scoped BigOperators
noncomputable section

variable {ι : Type*} [Fintype ι]

/-- Every finite rational vector is a positive rational multiple of an integral
vector. The common denominator is the existing matrix LCM construction. -/
theorem rational_vector_eq_pos_smul_integer (x : ι → ℚ) :
    ∃ r : ℚ, 0 < r ∧ ∃ y : ι → ℤ, x = r • (fun i => (y i : ℚ)) := by
  let C : Matrix ι Unit ℚ := fun i _ => x i
  refine ⟨(C.den : ℚ)⁻¹, inv_pos.mpr ?_, (fun i => C.num i ()), ?_⟩
  · exact_mod_cast Nat.pos_of_ne_zero C.den_ne_zero
  · funext i
    exact (congrFun (congrFun C.inv_denom_smul_num i) ()).symm

/-- Nonnegativity on all integer vectors extends to rational vectors. -/
theorem matrix_rat_nonneg_of_int_nonneg (A : Matrix ι ι ℤ)
    (hA : ∀ x : ι → ℤ, 0 ≤ x ⬝ᵥ (A *ᵥ x)) (x : ι → ℚ) :
    0 ≤ x ⬝ᵥ (A.map (Int.cast : ℤ → ℚ) *ᵥ x) := by
  obtain ⟨r, hr, y, rfl⟩ := rational_vector_eq_pos_smul_integer x
  have hy : 0 ≤ (fun i => (y i : ℚ)) ⬝ᵥ
      (A.map (Int.cast : ℤ → ℚ) *ᵥ (fun i => (y i : ℚ))) := by
    simpa only [dotProduct, mulVec, map_apply, Int.cast_sum, Int.cast_mul] using
      (Int.cast_nonneg (R := ℚ) (hA y))
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul]
  exact mul_nonneg hr.le (mul_nonneg hr.le hy)

/-- Strict integral positivity extends to rational vectors by clearing one
common denominator. -/
theorem matrix_rat_positive_of_int_positive (A : Matrix ι ι ℤ)
    (hA : ∀ x : ι → ℤ, x ≠ 0 → 0 < x ⬝ᵥ (A *ᵥ x))
    (x : ι → ℚ) (hx : x ≠ 0) :
    0 < x ⬝ᵥ (A.map (Int.cast : ℤ → ℚ) *ᵥ x) := by
  obtain ⟨r, hr, y, hxy⟩ := rational_vector_eq_pos_smul_integer x
  have hy0 : y ≠ 0 := by
    intro hy
    apply hx
    simp only [hxy, hy, Pi.zero_apply, Int.cast_zero]
    exact smul_zero r
  have hy : 0 < (fun i => (y i : ℚ)) ⬝ᵥ
      (A.map (Int.cast : ℤ → ℚ) *ᵥ (fun i => (y i : ℚ))) := by
    simpa only [dotProduct, mulVec, map_apply, Int.cast_sum, Int.cast_mul] using
      (Int.cast_pos (R := ℚ)).mpr (hA y hy0)
  rw [hxy, mulVec_smul, smul_dotProduct, dotProduct_smul]
  exact mul_pos hr (mul_pos hr hy)

/-- Integer nonnegativity gives real nonnegativity by rational density and
continuity of the actual matrix polynomial. -/
theorem matrix_real_nonneg_of_int_nonneg (A : Matrix ι ι ℤ)
    (hA : ∀ x : ι → ℤ, 0 ≤ x ⬝ᵥ (A *ᵥ x)) (x : ι → ℝ) :
    0 ≤ x ⬝ᵥ (A.map (Int.cast : ℤ → ℝ) *ᵥ x) := by
  have hd : DenseRange (fun x : ι → ℚ => fun i => (x i : ℝ)) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  refine hd.induction_on x ?_ ?_
  · apply isClosed_le continuous_const
    simp only [dotProduct, mulVec]
    fun_prop
  · intro y
    simpa only [dotProduct, mulVec, map_apply, Rat.cast_sum, Rat.cast_mul,
      Rat.cast_intCast] using
      (Rat.cast_nonneg (K := ℝ)).mpr (matrix_rat_nonneg_of_int_nonneg A hA y)

/-- A symmetric integral matrix nonnegative on integer vectors is positive
semidefinite over the reals. -/
theorem matrix_real_posSemidef_of_int_nonneg (A : Matrix ι ι ℤ)
    (hS : A.IsSymm) (hA : ∀ x : ι → ℤ, 0 ≤ x ⬝ᵥ (A *ᵥ x)) :
    (A.map (Int.cast : ℤ → ℝ)).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    simpa using congrArg (Int.cast : ℤ → ℝ) (congrFun (congrFun hS i) j)
  · intro x
    simpa using matrix_real_nonneg_of_int_nonneg A hA x

/-- Strict positivity on nonzero integral vectors implies genuine real positive
definiteness. Rational positive definiteness supplies nonsingularity; no
unimodularity or real-positivity hypothesis is smuggled into the conclusion. -/
theorem matrix_real_posDef_of_int_positive [DecidableEq ι] (A : Matrix ι ι ℤ)
    (hS : A.IsSymm) (hA : ∀ x : ι → ℤ, x ≠ 0 → 0 < x ⬝ᵥ (A *ᵥ x)) :
    (A.map (Int.cast : ℤ → ℝ)).PosDef := by
  have hQ : (A.map (Int.cast : ℤ → ℚ)).PosDef := by
    apply PosDef.of_dotProduct_mulVec_pos
    · ext i j
      simpa using congrArg (Int.cast : ℤ → ℚ) (congrFun (congrFun hS i) j)
    · intro x hx
      simpa using matrix_rat_positive_of_int_positive A hA x hx
  have hR : (A.map (Int.cast : ℤ → ℝ)).PosSemidef :=
    matrix_real_posSemidef_of_int_nonneg A hS (fun x => by
      by_cases hx : x = 0
      · simp [hx]
      · exact (hA x hx).le)
  apply hR.posDef_iff_det_ne_zero.mpr
  have hdetQ : (A.map (Int.cast : ℤ → ℚ)).det ≠ 0 :=
    hQ.posSemidef.posDef_iff_det_ne_zero.mp hQ
  have hdetZ : A.det ≠ 0 := by
    intro hz
    apply hdetQ
    rw [← Int.cast_det, hz, Int.cast_zero]
  rw [← Int.cast_det]
  exact (Int.cast_ne_zero (α := ℝ)).mpr hdetZ

/-- The actual Gram matrix of a positive integral bilinear form is positive
definite after extension of scalars to the reals. -/
theorem integralForm_realMatrix_posDef
    {V : Type*} [AddCommGroup V] [Module ℤ V] [DecidableEq ι]
    (b : Basis ι ℤ V) (B : LinearMap.BilinForm ℤ V)
    (hS : B.IsSymm) (hP : PositiveDefinite B) :
    ((LinearMap.BilinForm.toMatrix b B).map (Int.cast : ℤ → ℝ)).PosDef := by
  apply matrix_real_posDef_of_int_positive
  · exact (LinearMap.BilinForm.isSymm_toMatrix_iff_isSymm b).mpr hS
  · intro x hx
    rw [B.dotProduct_toMatrix_mulVec b]
    apply hP
    intro he
    apply hx
    exact b.equivFun.symm.injective (he.trans b.equivFun.symm.map_zero.symm)

/-- A genuine real positive definite matrix has a uniform positive quadratic
lower bound in Euclidean coordinates. The proof includes the zero-rank case
through the compact-set minimum theorem for a possibly empty unit sphere. -/
theorem matrix_posDef_exists_coordinate_lower_bound (A : Matrix ι ι ℝ)
    (hA : A.PosDef) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : ι → ℝ, δ * (∑ i, x i ^ 2) ≤ x ⬝ᵥ (A *ᵥ x) := by
  let q : EuclideanSpace ℝ ι → ℝ := fun x =>
    (WithLp.ofLp x) ⬝ᵥ (A *ᵥ WithLp.ofLp x)
  have hq : Continuous q := by
    dsimp [q]
    simp only [dotProduct, mulVec]
    fun_prop
  have hpos : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ ι) 1, 0 < q x := by
    intro x hx
    have hn : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
    have hx0 : WithLp.ofLp x ≠ 0 := by
      intro he
      have : x = 0 := WithLp.ofLp_injective 2 he
      simp [this] at hn
    simpa [q] using hA.dotProduct_mulVec_pos hx0
  obtain ⟨δ, hδ, hδq⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ ι) 1).exists_forall_le'
      hq.continuousOn hpos
  refine ⟨δ, hδ, ?_⟩
  intro x
  let v : EuclideanSpace ℝ ι := WithLp.toLp 2 x
  have hv : WithLp.ofLp v = x := rfl
  by_cases hv0 : v = 0
  · have hx0 : x = 0 := congrArg WithLp.ofLp hv0
    simp [hx0]
  · have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have hm : (‖v‖⁻¹ : ℝ) • v ∈ Metric.sphere (0 : EuclideanSpace ℝ ι) 1 := by
      rw [mem_sphere_zero_iff_norm]
      exact norm_smul_inv_norm hv0
    have hb := hδq _ hm
    have hscale : q ((‖v‖⁻¹ : ℝ) • v) = ‖v‖⁻¹ * (‖v‖⁻¹ * q v) := by
      simp only [q, WithLp.ofLp_smul, mulVec_smul, smul_dotProduct,
        dotProduct_smul, smul_eq_mul]
    rw [hscale] at hb
    have hbound : δ * ‖v‖ ^ 2 ≤ q v := by
      have h := mul_le_mul_of_nonneg_left hb (sq_nonneg ‖v‖)
      field_simp at h
      nlinarith
    simpa only [EuclideanSpace.real_norm_sq_eq, q, hv] using hbound

/-- Uniform Gaussian coercivity for a positive integral matrix, with its
positive constant produced from the actual form. -/
theorem matrix_int_positive_exists_coordinate_lower_bound [DecidableEq ι]
    (A : Matrix ι ι ℤ) (hS : A.IsSymm)
    (hA : ∀ x : ι → ℤ, x ≠ 0 → 0 < x ⬝ᵥ (A *ᵥ x)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : ι → ℤ,
      δ * (∑ i, (x i : ℝ) ^ 2) ≤ ((x ⬝ᵥ (A *ᵥ x) : ℤ) : ℝ) := by
  obtain ⟨δ, hδ, hbound⟩ := matrix_posDef_exists_coordinate_lower_bound
    (A.map (Int.cast : ℤ → ℝ)) (matrix_real_posDef_of_int_positive A hS hA)
  refine ⟨δ, hδ, fun x => ?_⟩
  simpa only [dotProduct, mulVec, map_apply, Int.cast_sum, Int.cast_mul] using
    hbound (fun i => (x i : ℝ))

/-- The actual integral form has the coordinate lower bound needed by the
Gaussian summability theorem, in any chosen finite integral basis. -/
theorem integralForm_exists_coordinate_lower_bound
    {V : Type*} [AddCommGroup V] [Module ℤ V] [DecidableEq ι]
    (b : Basis ι ℤ V) (B : LinearMap.BilinForm ℤ V)
    (hS : B.IsSymm) (hP : PositiveDefinite B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : V,
      δ * (∑ i, (b.equivFun v i : ℝ) ^ 2) ≤ (B v v : ℝ) := by
  obtain ⟨δ, hδ, hbound⟩ := matrix_posDef_exists_coordinate_lower_bound
    ((LinearMap.BilinForm.toMatrix b B).map (Int.cast : ℤ → ℝ))
    (integralForm_realMatrix_posDef b B hS hP)
  refine ⟨δ, hδ, fun v => ?_⟩
  have h := hbound (fun i => (b.equivFun v i : ℝ))
  have he : (B v v : ℝ) = (fun i => (b.equivFun v i : ℝ)) ⬝ᵥ
      ((LinearMap.BilinForm.toMatrix b B).map (Int.cast : ℤ → ℝ) *ᵥ
        (fun i => (b.equivFun v i : ℝ))) := by
    rw [B.apply_eq_dotProduct_toMatrix_mulVec b]
    simp only [dotProduct, mulVec, map_apply, Int.cast_sum, Int.cast_mul,
      Basis.equivFun_apply]
  rw [he]
  exact h

end
end IndexTheory.Donaldson
