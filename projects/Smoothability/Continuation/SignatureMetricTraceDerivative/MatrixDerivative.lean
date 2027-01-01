import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-! Finite-matrix calculus for actual metric contraction in a parallel frame. -/
noncomputable section
open Bundle
open scoped Manifold BigOperators
namespace Matrix
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {x : M}

omit [DecidableEq ι] in
private theorem sum_zero_derivative (f : ι → M → ℝ)
    (h : ∀ i, HasMFDerivAt I 𝓘(ℝ) (f i) x 0) :
    HasMFDerivAt I 𝓘(ℝ) (fun y => ∑ i, f i y) x 0 := by
  classical
  have hs : HasMFDerivAt I 𝓘(ℝ) (∑ i, f i) x
      (∑ _i : ι, (0 : TangentSpace I x →L[ℝ] ℝ)) :=
    HasMFDerivAt.sum (t := Finset.univ) (fun i _ => h i)
  have heq : (fun y => ∑ i, f i y) = ∑ i, f i := by
    funext y
    exact (Finset.sum_apply y Finset.univ f).symm
  rw [heq]
  apply hs.congr_mfderiv
  change (∑ _i : ι, (0 : TangentSpace I x →L[ℝ] ℝ)) = 0
  exact Finset.sum_const_zero

omit [DecidableEq ι] in
private theorem prod_zero_derivative (f : ι → M → ℝ)
    (h : ∀ i, HasMFDerivAt I 𝓘(ℝ) (f i) x 0) :
    HasMFDerivAt I 𝓘(ℝ) (fun y => ∏ i, f i y) x 0 := by
  classical
  have hp : HasMFDerivAt I 𝓘(ℝ) (∏ i, f i) x
      (∑ i : ι, (∏ j ∈ Finset.univ.erase i, f j x) •
        (0 : TangentSpace I x →L[ℝ] ℝ)) :=
    HasMFDerivAt.prod (t := Finset.univ) (fun i _ => h i)
  have heq : (fun y => ∏ i, f i y) = ∏ i, f i := by
    funext y
    exact (Finset.prod_apply y Finset.univ f).symm
  rw [heq]
  apply hp.congr_mfderiv
  change (∑ i : ι, (∏ j ∈ Finset.univ.erase i, f j x) •
    (0 : TangentSpace I x →L[ℝ] ℝ)) = 0
  simp only [smul_zero, Finset.sum_const_zero]

private theorem mul_zero_derivative {f h : M → ℝ}
    (hf : HasMFDerivAt I 𝓘(ℝ) f x 0) (hh : HasMFDerivAt I 𝓘(ℝ) h x 0) :
    HasMFDerivAt I 𝓘(ℝ) (fun y => f y * h y) x 0 := by
  have hm : HasMFDerivAt I 𝓘(ℝ) (fun y => f y * h y) x
      (f x • (0 : TangentSpace I x →L[ℝ] ℝ) + h x • (0 : TangentSpace I x →L[ℝ] ℝ)) := hf.mul hh
  apply hm.congr_mfderiv
  change f x • (0 : TangentSpace I x →L[ℝ] ℝ) + h x • 0 = 0
  simp only [smul_zero, add_zero]

/-- Zero first derivative of all entries gives zero first derivative of the determinant. -/
theorem hasMFDerivAt_det_zero (A : M → Matrix ι ι ℝ)
    (hA : ∀ i j, HasMFDerivAt I 𝓘(ℝ) (fun y => A y i j) x 0) :
    HasMFDerivAt I 𝓘(ℝ) (fun y => (A y).det) x 0 := by
  have hexp : (fun y => (A y).det) =
      fun y => ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) * ∏ i, A y (σ i) i := by
    funext y
    rw [Matrix.det_apply]
    simp [Units.smul_def]
  rw [hexp]
  apply sum_zero_derivative
  intro σ
  exact mul_zero_derivative (hasMFDerivAt_const ..)
    (prod_zero_derivative _ (fun i => hA (σ i) i))

/-- At an invertible matrix, zero first derivative of its entries gives zero
first derivative of the actual nonsingular-inverse entries. -/
theorem hasMFDerivAt_inv_apply_zero (A : M → Matrix ι ι ℝ)
    (hA : ∀ i j, HasMFDerivAt I 𝓘(ℝ) (fun y => A y i j) x 0)
    (hdet : (A x).det ≠ 0) (i j : ι) :
    HasMFDerivAt I 𝓘(ℝ) (fun y => (A y)⁻¹ i j) x 0 := by
  have hadj : HasMFDerivAt I 𝓘(ℝ) (fun y => (A y).adjugate i j) x 0 := by
    have heq : (fun y => (A y).adjugate i j) =
        fun y => ((A y).updateRow j (Pi.single i (1 : ℝ))).det := by
      funext y
      exact Matrix.adjugate_apply _ _ _
    rw [heq]
    apply hasMFDerivAt_det_zero
    intro k l
    by_cases hkj : k = j
    · subst k
      have he : (fun y => ((A y).updateRow j (Pi.single i (1 : ℝ))) j l) =
          fun _ : M => (Pi.single i (1 : ℝ) : ι → ℝ) l := by
        funext y
        rw [Matrix.updateRow_self]
      rw [he]
      exact hasMFDerivAt_const ..
    · have he : (fun y => ((A y).updateRow j (Pi.single i (1 : ℝ))) k l) =
          fun y => A y k l := by
        funext y
        simp only [Matrix.updateRow_apply, hkj, ite_false]
      rw [he]
      exact hA k l
  have hinv : HasMFDerivAt I 𝓘(ℝ) (fun y => ((A y).det)⁻¹) x 0 := by
    have hi : HasMFDerivAt I 𝓘(ℝ) (fun y => ((A y).det)⁻¹) x
        (-((A x).det ^ 2)⁻¹ • (0 : TangentSpace I x →L[ℝ] ℝ)) :=
      (hasMFDerivAt_det_zero A hA).inv hdet
    apply hi.congr_mfderiv
    change -((A x).det ^ 2)⁻¹ • (0 : TangentSpace I x →L[ℝ] ℝ) = 0
    exact smul_zero _
  have heq : (fun y => (A y)⁻¹ i j) =
      fun y => ((A y).det)⁻¹ * (A y).adjugate i j := by
    funext y
    rw [Matrix.inv_def]
    change Ring.inverse (A y).det * (A y).adjugate i j = _
    rw [Ring.inverse_eq_inv]
  rw [heq]
  exact mul_zero_derivative hinv hadj

end Matrix
