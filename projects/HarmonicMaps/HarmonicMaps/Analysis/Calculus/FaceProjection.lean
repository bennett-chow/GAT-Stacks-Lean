/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Analysis.Integration.Measure.EuclideanCoordinates
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Radial face projection and its actual gradient pullback

The actual differential and its adjoint retain the normal correction. Classical
composition laws and the public vector-field components share the same private
differential calculation; no weak-gradient conclusion is assumed.
-/

noncomputable section
open scoped RealInnerProductSpace

namespace EuclideanSpace

variable {n : ℕ}

private def faceTail : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
    EuclideanSpace ℝ (Fin n) :=
  (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n))).comp
    (finSuccEquivProd n).toContinuousLinearMap

/-- Radial projection to face coordinates at height `h`, away from `x0 = 0`. -/
def faceProjection (h : ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin n) := (h / x 0) • faceTail x

private theorem hasFDerivAt_faceProjection (h : ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) (hx : x 0 ≠ 0) :
    HasFDerivAt (faceProjection h)
      ((h / x 0) • faceTail +
        ((-h / (x 0) ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) 0).smulRight (faceTail x)) x := by
  have hs : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin (n + 1)) => h / z 0)
      ((-h / (x 0) ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) 0) x := by
    have hi := ((hasFDerivAt_inv hx).comp x
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).hasFDerivAt).const_mul h
    convert hi using 1
    · funext z
      simp only [div_eq_mul_inv, Function.comp_apply]
      rfl
    · ext z
      simp only [smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      simp only [div_eq_mul_inv]
      ring
  exact hs.smul faceTail.hasFDerivAt

/-- The actual face-projection derivative retains its normal correction term. -/
theorem fderiv_faceProjection_apply (h : ℝ)
    (x v : EuclideanSpace ℝ (Fin (n + 1))) (hx : x 0 ≠ 0) :
    fderiv ℝ (faceProjection h) x v =
      (h / x 0) • (finSuccEquivProd n v).2 +
        (-h / (x 0) ^ 2 * v 0) • (finSuccEquivProd n x).2 := by
  rw [(hasFDerivAt_faceProjection h x hx).fderiv]
  rfl

private theorem adjoint_faceProjection_zero (h : ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) (hx : x 0 ≠ 0)
    (g : EuclideanSpace ℝ (Fin n)) :
    ((fderiv ℝ (faceProjection h) x).adjoint g) 0 =
      -h / (x 0) ^ 2 * ⟪g, (finSuccEquivProd n x).2⟫ := by
  have hi := (fderiv ℝ (faceProjection h) x).adjoint_inner_left
    (EuclideanSpace.single 0 1) g
  rw [EuclideanSpace.inner_single_right, fderiv_faceProjection_apply h x _ hx,
    finSuccEquivProd_single_zero] at hi
  simpa only [map_one, one_mul, PiLp.single_apply, ite_true, mul_one, smul_zero,
    zero_add, inner_smul_right, RCLike.conj_to_real] using hi

private theorem adjoint_faceProjection_succ (h : ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) (hx : x 0 ≠ 0)
    (g : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ((fderiv ℝ (faceProjection h) x).adjoint g) i.succ = (h / x 0) * g i := by
  have hi := (fderiv ℝ (faceProjection h) x).adjoint_inner_left
    (EuclideanSpace.single i.succ 1) g
  rw [EuclideanSpace.inner_single_right, fderiv_faceProjection_apply h x _ hx,
    finSuccEquivProd_single_succ] at hi
  simpa only [map_one, one_mul, PiLp.single_apply, (Fin.succ_ne_zero i).symm, ite_false,
    mul_zero, zero_smul, add_zero, inner_smul_right, EuclideanSpace.inner_single_right,
    RCLike.conj_to_real] using hi

/-- Exact scalar gradient energy under the actual projective face map. -/
theorem norm_sq_adjoint_fderiv_faceProjection (h : ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) (hx : x 0 ≠ 0)
    (g : EuclideanSpace ℝ (Fin n)) :
    ‖(fderiv ℝ (faceProjection h) x).adjoint g‖ ^ 2 =
      (h / x 0) ^ 2 * ‖g‖ ^ 2 +
        (h / (x 0) ^ 2) ^ 2 * ⟪g, (finSuccEquivProd n x).2⟫ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
  simp_rw [adjoint_faceProjection_zero h x hx g, adjoint_faceProjection_succ h x hx g,
    mul_pow]
  rw [← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]
  ring

/-- At the actual pyramid point, the scalar gradient scales by `t⁻²`,
with the full radial correction retained. -/
theorem norm_sq_adjoint_fderiv_faceProjection_pyramid
    {h t : ℝ} (hh : h ≠ 0) (ht : t ≠ 0)
    (y g : EuclideanSpace ℝ (Fin n)) :
    ‖(fderiv ℝ (faceProjection h)
      ((finSuccEquivProd n).symm (h * t, t • y))).adjoint g‖ ^ 2 =
      t⁻¹ ^ 2 * (‖g‖ ^ 2 + h⁻¹ ^ 2 * ⟪g, y⟫ ^ 2) := by
  have hx : ((finSuccEquivProd n).symm (h * t, t • y)) 0 = h * t :=
    congrArg Prod.fst ((finSuccEquivProd n).apply_symm_apply (h * t, t • y))
  rw [norm_sq_adjoint_fderiv_faceProjection h _ (by rw [hx]; exact mul_ne_zero hh ht),
    hx, ContinuousLinearEquiv.apply_symm_apply, inner_smul_right]
  field_simp

/-- The exact cubical dimension factor for the actual inverse face projection. -/
theorem norm_sq_adjoint_fderiv_faceProjection_pyramid_le
    {h t : ℝ} (hh : 0 < h) (ht : t ≠ 0)
    (y g : EuclideanSpace ℝ (Fin n)) (hy : ∀ i, |y i| ≤ h) :
    ‖(fderiv ℝ (faceProjection h)
      ((finSuccEquivProd n).symm (h * t, t • y))).adjoint g‖ ^ 2 ≤
      ((n : ℝ) + 1) * t⁻¹ ^ 2 * ‖g‖ ^ 2 := by
  have hy2 : ‖y‖ ^ 2 ≤ (n : ℝ) * h ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      ∑ i, (y i) ^ 2 ≤ ∑ _ : Fin n, h ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [sq_abs] using
          (sq_le_sq₀ (abs_nonneg (y i)) hh.le).mpr (hy i)
      _ = (n : ℝ) * h ^ 2 := by simp
  have hinner : ⟪g, y⟫ ^ 2 ≤ ‖g‖ ^ 2 * ((n : ℝ) * h ^ 2) := by
    have hc := real_inner_mul_inner_self_le g y
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hc
    have hc2 : ⟪g, y⟫ ^ 2 ≤ ‖g‖ ^ 2 * ‖y‖ ^ 2 := by
      simpa only [pow_two] using hc
    exact hc2.trans (mul_le_mul_of_nonneg_left hy2 (sq_nonneg ‖g‖))
  rw [norm_sq_adjoint_fderiv_faceProjection_pyramid hh.ne' ht]
  calc
    t⁻¹ ^ 2 * (‖g‖ ^ 2 + h⁻¹ ^ 2 * ⟪g, y⟫ ^ 2) ≤
        t⁻¹ ^ 2 * (‖g‖ ^ 2 + h⁻¹ ^ 2 * (‖g‖ ^ 2 * ((n : ℝ) * h ^ 2))) :=
      mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hinner (sq_nonneg h⁻¹)))
        (sq_nonneg t⁻¹)
    _ = ((n : ℝ) + 1) * t⁻¹ ^ 2 * ‖g‖ ^ 2 := by
      field_simp
      ring

end EuclideanSpace
end

noncomputable section
open scoped RealInnerProductSpace

namespace EuclideanSpace

variable {n : ℕ}

/-- Radial projection actually returns the original face point on each nonzero ray. -/
theorem faceProjection_pyramid {h t : ℝ} (hh : h ≠ 0) (ht : t ≠ 0)
    (y : EuclideanSpace ℝ (Fin n)) :
    faceProjection h ((finSuccEquivProd n).symm (h * t, t • y)) = y := by
  have hx : ((finSuccEquivProd n).symm (h * t, t • y)) 0 = h * t :=
    congrArg Prod.fst ((finSuccEquivProd n).apply_symm_apply (h * t, t • y))
  change (h / ((finSuccEquivProd n).symm (h * t, t • y)) 0) •
    (finSuccEquivProd n ((finSuccEquivProd n).symm (h * t, t • y))).2 = y
  rw [hx, ContinuousLinearEquiv.apply_symm_apply, smul_smul]
  have hc : h / (h * t) * t = 1 := by field_simp
  rw [hc, one_smul]

/-- Classical composition with the actual face projection has its adjoint gradient. -/
theorem hasGradientAt_comp_faceProjection (h : ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) (hx : x 0 ≠ 0)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n)}
    (hf : HasGradientAt f g (faceProjection h x)) :
    HasGradientAt (f ∘ faceProjection h) ((fderiv ℝ (faceProjection h) x).adjoint g) x := by
  apply hasGradientAt_iff_hasFDerivAt.mpr
  have hp := (hasFDerivAt_faceProjection h x hx).differentiableAt.hasFDerivAt
  convert hf.hasFDerivAt.comp x hp using 1
  ext v
  exact (fderiv ℝ (faceProjection h) x).adjoint_inner_left v g

/-- Exact classical energy of the actual scalar degree-zero extension at a pyramid point. -/
theorem norm_sq_gradient_comp_faceProjection_pyramid
    {h t : ℝ} (hh : h ≠ 0) (ht : t ≠ 0)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f y) :
    ‖gradient (f ∘ faceProjection h) ((finSuccEquivProd n).symm (h * t, t • y))‖ ^ 2 =
      t⁻¹ ^ 2 * (‖gradient f y‖ ^ 2 + h⁻¹ ^ 2 * ⟪gradient f y, y⟫ ^ 2) := by
  have hx : ((finSuccEquivProd n).symm (h * t, t • y)) 0 = h * t :=
    congrArg Prod.fst ((finSuccEquivProd n).apply_symm_apply (h * t, t • y))
  have hg : HasGradientAt f (gradient f y)
      (faceProjection h ((finSuccEquivProd n).symm (h * t, t • y))) := by
    rw [faceProjection_pyramid hh ht]
    exact hf.hasGradientAt
  rw [(hasGradientAt_comp_faceProjection h _ (by rw [hx]; exact mul_ne_zero hh ht) hg).gradient]
  exact norm_sq_adjoint_fderiv_faceProjection_pyramid hh ht y (gradient f y)

end EuclideanSpace
end

noncomputable section
open Set MeasureTheory Module
open scoped ENNReal RealInnerProductSpace

namespace EuclideanSpace

variable {n : ℕ}

/-- Pull a face vector field back by the actual differential of radial projection. -/
def faceGradientPullback (h : ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  (fderiv ℝ (faceProjection h) x).adjoint (g (faceProjection h x))

/-- The actual normal component, expressed in the same projected face coordinates. -/
theorem faceGradientPullback_zero (h : ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin (n + 1))) (hx : x 0 ≠ 0) :
    faceGradientPullback h g x 0 =
      -(x 0)⁻¹ * ⟪g (faceProjection h x), faceProjection h x⟫ := by
  rw [faceGradientPullback, adjoint_faceProjection_zero h x hx]
  change -h / (x 0) ^ 2 * ⟪g (faceProjection h x), (finSuccEquivProd n x).2⟫ =
    -(x 0)⁻¹ * ⟪g (faceProjection h x), (h / x 0) • (finSuccEquivProd n x).2⟫
  rw [inner_smul_right]
  field_simp

/-- The actual tangential components use the same face vector field. -/
theorem faceGradientPullback_succ (h : ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin (n + 1))) (hx : x 0 ≠ 0) (i : Fin n) :
    faceGradientPullback h g x i.succ = (h / x 0) * g (faceProjection h x) i :=
  adjoint_faceProjection_succ h x hx _ i

end EuclideanSpace
end
