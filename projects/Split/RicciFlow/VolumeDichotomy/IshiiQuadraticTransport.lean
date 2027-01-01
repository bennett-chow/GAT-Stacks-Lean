/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Transport of upper tests at a degenerate diffusion

Diagonalize the test Hessian. In each eigendirection only one scalar
quadratic form of each principal coefficient enters the trace. Rescaling
that direction transports its variance. A zero starting variance is
controlled by the semiconvex lower bound on the test Hessian.
-/

noncomputable section
open scoped RealInnerProductSpace Matrix
namespace RicciFlow.VolumeDichotomy

variable {F ι : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [Fintype ι]

private theorem exists_diagonal_representation (H : F →L[ℝ] F →L[ℝ] ℝ)
    (hH : ∀ z w, H z w = H w z) :
    ∃ (o : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
      (eig : Fin (Module.finrank ℝ F) → ℝ),
      ∀ z w, H z w = ∑ k, eig k * (o.repr z k * o.repr w k) := by
  let S : F →ₗ[ℝ] F :=
    (InnerProductSpace.toDual ℝ F).symm.toLinearEquiv.toLinearMap.comp H.toLinearMap
  have hinner (z w : F) : inner ℝ (S z) w = H z w := InnerProductSpace.toDual_symm_apply
  have hsym : S.IsSymmetric := fun z w => by
    rw [hinner, real_inner_comm (S w) z, hinner, hH]
  let o := hsym.eigenvectorBasis rfl
  let eig := hsym.eigenvalues rfl
  refine ⟨o, eig, fun z w => ?_⟩
  rw [← hinner, ← o.sum_inner_mul_inner (S z) w]
  apply Finset.sum_congr rfl
  intro k _
  rw [real_inner_comm (o k) (S z), ← o.repr_apply_apply, ← o.repr_apply_apply,
    hsym.eigenvectorBasis_apply_self_apply rfl z k]
  change eig k * o.repr z k * o.repr w k = _
  ring

omit [FiniteDimensional ℝ F] in
private theorem trace_of_diagonal {κ : Type*} [Fintype κ] (A : Matrix ι ι ℝ)
    (e : ι → F) (o : OrthonormalBasis κ ℝ F) (d : κ → ℝ) :
    (∑ i, ∑ j, A i j * ∑ k, d k * (o.repr (e i) k * o.repr (e j) k)) =
      ∑ k, d k * ((fun i => o.repr (e i) k) ⬝ᵥ (A *ᵥ (fun i => o.repr (e i) k))) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  conv_lhs =>
    enter [2, i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- For two nonnegative scalar variances, the best affine change in one
Hessian eigendirection costs at most the square of the square-root change,
divided by the convolution scale. -/
private theorem variance_transport_le {a b h t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hlower : -t ≤ h) :
    let m := Real.sqrt a / Real.sqrt b
    b * (h * m ^ 2 + t * (m - 1) ^ 2) - a * h ≤
      t * (Real.sqrt a - Real.sqrt b) ^ 2 := by
  dsimp only
  by_cases hz : b = 0
  · subst b
    simp only [Real.sqrt_zero, div_zero, zero_mul, zero_sub, sub_zero, Real.sq_sqrt ha]
    nlinarith only [mul_le_mul_of_nonneg_left hlower ha]
  · have hs : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr (lt_of_le_of_ne hb (Ne.symm hz))).ne'
    rw [← Real.sq_sqrt hb, ← Real.sq_sqrt ha]
    simp only [Real.sqrt_sq (Real.sqrt_nonneg _)]
    field_simp
    exact le_of_eq (by ring)

/-- The affine contact estimate for arbitrary positive semidefinite
principal matrices. The input bounds the square roots of their quadratic
forms in every unit direction. -/
theorem exists_ishii_affine_transport (e : ι → F) (A B : Matrix ι ι ℝ)
    (ha : A.PosSemidef) (hb : B.PosSemidef) (H : F →L[ℝ] F →L[ℝ] ℝ)
    (hsym : ∀ z w, H z w = H w z) {t D : ℝ} (ht : 0 ≤ t)
    (hlower : ∀ z, -t * ‖z‖ ^ 2 ≤ H z z)
    (hd : ∀ z : F, ‖z‖ = 1 →
      let v := fun i => inner ℝ z (e i)
      |Real.sqrt (v ⬝ᵥ (A *ᵥ v)) - Real.sqrt (v ⬝ᵥ (B *ᵥ v))| ≤ D) :
    ∃ T : F →L[ℝ] F,
      (∑ i, ∑ j, B i j * (H (T (e i)) (T (e j)) +
        t * inner ℝ (T (e i) - e i) (T (e j) - e j))) -
        (∑ i, ∑ j, A i j * H (e i) (e j)) ≤
          (Module.finrank ℝ F : ℝ) * (t * D ^ 2) := by
  classical
  obtain ⟨o, eig, hH⟩ := exists_diagonal_representation H hsym
  let v (k : Fin (Module.finrank ℝ F)) (i : ι) := o.repr (e i) k
  let a k := v k ⬝ᵥ (A *ᵥ v k)
  let b k := v k ⬝ᵥ (B *ᵥ v k)
  let m k := Real.sqrt (a k) / Real.sqrt (b k)
  let T : F →L[ℝ] F := ∑ k, (innerSL ℝ (o k)).smulRight (m k • o k)
  have hT (z : F) (k) : o.repr (T z) k = m k * o.repr z k := by
    rw [o.repr_apply_apply, o.repr_apply_apply]
    simp only [T, sum_apply, ContinuousLinearMap.smulRight_apply, inner_sum, real_inner_smul_right,
      innerSL_apply_apply, orthonormal_iff_ite.mp o.orthonormal, mul_ite, mul_zero, mul_one,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  have hrepr (z w : F) : inner ℝ z w = ∑ k, o.repr z k * o.repr w k := by
    rw [← o.sum_inner_mul_inner z w]
    exact Finset.sum_congr rfl fun k _ => by
      rw [o.repr_apply_apply, o.repr_apply_apply, real_inner_comm (o k) z]
  let d k := eig k * m k ^ 2 + t * (m k - 1) ^ 2
  have hnew (z w : F) : H (T z) (T w) + t * inner ℝ (T z - z) (T w - w) =
      ∑ k, d k * (o.repr z k * o.repr w k) := by
    rw [hH, hrepr, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    simp only [map_sub, PiLp.sub_apply, hT, d]
    ring
  refine ⟨T, ?_⟩
  simp_rw [hnew, hH]
  rw [trace_of_diagonal B e o d, trace_of_diagonal A e o eig, ← Finset.sum_sub_distrib]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (f := fun k => d k * b k - eig k * a k)
    (g := fun _ => t * D ^ 2) fun k _ => by
      have heig : -t ≤ eig k := by
        simpa [hH, o.repr_self, PiLp.single_apply, o.norm_eq_one] using hlower (o k)
      have hdiff := hd (o k) (o.norm_eq_one k)
      simp only [← o.repr_apply_apply] at hdiff
      change |Real.sqrt (a k) - Real.sqrt (b k)| ≤ D at hdiff
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
      rw [sq_abs] at hsq
      have htransport := variance_transport_le
        (by simpa only [a, star_trivial] using ha.dotProduct_mulVec_nonneg (v k))
        (by simpa only [b, star_trivial] using hb.dotProduct_mulVec_nonneg (v k))
        heig
      change b k * d k - a k * eig k ≤ t * (Real.sqrt (a k) - Real.sqrt (b k)) ^ 2 at htransport
      rw [mul_comm (b k), mul_comm (a k)] at htransport
      exact htransport.trans (mul_le_mul_of_nonneg_left hsq ht)
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hsum

end RicciFlow.VolumeDichotomy
