/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenFiberChartCoisometry
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus
import Mathlib.Algebra.Order.Chebyshev

/-! # From an almost orthonormal Gram matrix to a lower bound for the chart derivative

Let `f : Fin k → M → ℝ` have gradients at `z` whose Gram matrix is within `β` of the identity,
`(k + 1) β ≤ 3/4`, and `L : E → T_z M` a `g`-isometry. Then `T w = (df_i(L w))_i` satisfies
`‖u‖ ≤ 2 ‖T* u‖`. The test vector for `u` is `v = L⁻¹ X`, `X = Σ uᵢ ∇fᵢ`: both `‖v‖²` and
`⟪u, T v⟫` equal `|X|² = Σ uᵢ uⱼ Aᵢⱼ ≥ (1 - k β) ‖u‖² ≥ ‖u‖²/4`.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff RealInnerProductSpace

namespace RicciFlow.Bamler.Structure

/-- The quadratic form of an almost identity matrix: `Σ uᵢ uⱼ Aᵢⱼ ≥ ‖u‖²/4`. -/
theorem fiberChart_quadratic_lower {k : ℕ} (A : Fin k → Fin k → ℝ) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ : ((k : ℝ) + 1) * β ≤ 3 / 4)
    (hA : ∀ i j, |A i j - (if i = j then 1 else 0)| ≤ β) (u : EuclideanSpace ℝ (Fin k)) :
    ‖u‖ ^ 2 ≤ 4 * ∑ i, ∑ j, u i * u j * A i j := by
  set S : ℝ := ∑ i, u i ^ 2 with hSdef
  have hS : ‖u‖ ^ 2 = S := EuclideanSpace.real_norm_sq_eq u
  set e : Fin k → Fin k → ℝ := fun i j => A i j - (if i = j then 1 else 0) with hedef
  have hdiag : ∀ i, ∑ j, u i * u j * (if i = j then (1 : ℝ) else 0) = u i ^ 2 := by
    intro i
    simp [sq]
  have hsplit : ∑ i, ∑ j, u i * u j * A i j = S + ∑ i, ∑ j, u i * u j * e i j := by
    have h : ∀ i j, u i * u j * A i j =
        u i * u j * (if i = j then (1 : ℝ) else 0) + u i * u j * e i j := by
      intro i j
      simp only [e]
      ring
    simp only [h, Finset.sum_add_distrib, hdiag, S]
  have hE : |∑ i, ∑ j, u i * u j * e i j| ≤ β * (∑ i, |u i|) ^ 2 := by
    calc |∑ i, ∑ j, u i * u j * e i j| ≤ ∑ i, |∑ j, u i * u j * e i j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, |u i * u j * e i j| :=
          Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, β * (|u i| * |u j|) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_mul]
          have := hA i j
          have h0 : 0 ≤ |u i| * |u j| := by positivity
          nlinarith
      _ = β * (∑ i, |u i|) ^ 2 := by
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
  have hC : (∑ i, |u i|) ^ 2 ≤ (k : ℝ) * S := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin k)))
      (f := fun i => |u i|)
    simpa [sq_abs, S] using h
  have hS0 : 0 ≤ S := by rw [← hS]; positivity
  have hkβ : (k : ℝ) * β ≤ 3 / 4 := by nlinarith
  have hlow : -(β * (∑ i, |u i|) ^ 2) ≤ ∑ i, ∑ j, u i * u j * e i j := (abs_le.mp hE).1
  have hβC : β * (∑ i, |u i|) ^ 2 ≤ β * ((k : ℝ) * S) := mul_le_mul_of_nonneg_left hC hβ0
  rw [hsplit, hS]
  nlinarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

/-- **Gram lower bound for the chart derivative.** If the gradients of `f i` at `z` are
`β`-orthonormal with `(k + 1) β ≤ 3/4`, `L` is a `g`-isometry and `T w = (df_i(L w))_i`, then
`‖u‖ ≤ 2 ‖T* u‖`. -/
theorem fiberChart_gram_lower_adjoint (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (z : M)
    {k : ℕ} (f : Fin k → M → ℝ) (L : E →L[ℝ] E) (hL : ∀ v, g.inner z (L v) (L v) = ‖v‖ ^ 2)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : ((k : ℝ) + 1) * β ≤ 3 / 4)
    (hA : ∀ i j, |g.inner z (gradientFun g (f i) z) (gradientFun g (f j) z) -
      (if i = j then 1 else 0)| ≤ β)
    (T : E →L[ℝ] EuclideanSpace ℝ (Fin k))
    (hT : ∀ w i, T w i = @id ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (f i) z (L w)))
    (u : EuclideanSpace ℝ (Fin k)) :
    ‖u‖ ≤ 2 * ‖ContinuousLinearMap.adjoint T u‖ := by
  refine fiberChart_norm_le_two_adjoint T (fun u => ?_) u
  set A : Fin k → Fin k → ℝ := fun i j =>
    g.inner z (gradientFun g (f i) z) (gradientFun g (f j) z) with hAdef
  set X : TangentSpace 𝓘(ℝ, E) z := ∑ i, u i • gradientFun g (f i) z with hXdef
  have hLinj : Function.Injective L := by
    intro a b hab
    have h := hL (a - b)
    have hz : L (a - b) = 0 := by rw [map_sub, hab, sub_self]
    rw [hz] at h
    change g.inner z (0 : TangentSpace 𝓘(ℝ, E) z) (0 : TangentSpace 𝓘(ℝ, E) z) = _ at h
    rw [map_zero] at h
    have h0 : ‖a - b‖ = 0 := by nlinarith [norm_nonneg (a - b)]
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective (f := (L : E →ₗ[ℝ] E))).mp hLinj X
  have hv' : L v = X := hv
  have hgX : ∀ i, g.inner z (gradientFun g (f i) z) X = ∑ j, u j * A i j := by
    intro i
    simp only [X, map_sum, map_smul, smul_eq_mul, A]
  have hTv : ∀ i, T v i = ∑ j, u j * A i j := by
    intro i
    rw [hT, hv', ← hgX]
    exact (inner_gradientFun g (f i) z X).symm
  have hXX : g.inner z X X = ∑ i, ∑ j, u i * u j * A i j := by
    have h1 : g.inner z X = ∑ i, u i • g.inner z (gradientFun g (f i) z) := by
      rw [hXdef, map_sum]
      simp only [map_smul]
    have h : g.inner z X X = ∑ i, u i * g.inner z (gradientFun g (f i) z) X := by
      rw [h1]
      simp only [sum_apply, smul_apply, smul_eq_mul]
    rw [h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hgX, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hinner : ⟪u, T v⟫ = ∑ i, ∑ j, u i * u j * A i j := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [RCLike.inner_apply', conj_trivial, hTv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  refine ⟨v, ?_, ?_⟩
  · rw [hinner, ← hXX, ← hv', hL]
  · rw [hinner]
    exact fiberChart_quadratic_lower A hβ0 hβ hA u

end RicciFlow.Bamler.Structure
