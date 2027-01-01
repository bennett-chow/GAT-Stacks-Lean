/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.Complex.LeviForm
import RicciFlow.Complex.FubiniStudyPotential
import RicciFlow.Complex.FubiniStudy

/-! # The Fubini–Study potential `log(1 + |z|²)` is strictly plurisubharmonic

Source: Differential Geometry Stacks Project, *complex geometry*,
`kahler-geometry/kahler-potentials.html#positivity` and `#projective-space`.

On `ℂⁿ` write `|z|² = ∑ᵢ |zᵢ|²`, `w = 1 + |z|²`, and let `φ(z) = log(1 + |z|²)`, the
Fubini–Study potential in an affine chart of `ℂℙⁿ`. Let `H(v, w) = ∂_v ∂̄_w φ (z)` be its complex
Hessian (`RicciFlow.Complex.Wirtinger.complexHessian`) and `i ∂∂̄ φ` its Levi form
(`RicciFlow.Complex.LeviForm.leviForm`, `(i ∂∂̄ φ)(X, Y) = −2 Im H(X, Y)`). We prove:

* `complexHessian_eq_sum`: for any `f` of class `C²`, the complex Hessian is sesquilinear,
  `H(v, w) = ∑ⱼₖ vⱼ w̄ₖ H(eⱼ, eₖ)`, so it is determined by the matrix `f_{j k̄}`.
* `complexHessian_potential_re_pos`: for `v ≠ 0`, `Re H(v, v) > 0`. With
  `H(eⱼ, eₖ) = (w δⱼₖ − z̄ⱼ zₖ) / w²` (`complexHessian_log_one_add_normSq`) this is
  `H(v, v) = (w |v|² − |∑ⱼ z̄ⱼ vⱼ|²) / w² ≥ |v|² / w²` by Cauchy–Schwarz
  (`RicciFlow.Complex.FubiniStudy.hessian_posDef`, applied to the vector `v̄`).
* `leviForm_potential_pos` (headline): `(i ∂∂̄ φ)(X, i X) = 2 Re H(X, X) > 0` for `X ≠ 0`,
  that is, `i ∂∂̄ log(1 + |z|²)` is a positive `(1,1)`-form: `φ` is strictly plurisubharmonic
  and `ω_FS = i ∂∂̄ φ` is positive on the affine chart. This is the positivity half of the
  statement that `ω_FS` is a Kähler form; closedness is not formalized here.
-/

namespace RicciFlow.Complex.FubiniStudyPsh

open RicciFlow.Complex.Wirtinger RicciFlow.Complex.LeviForm Matrix
open scoped ComplexOrder

section Sesquilinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The complex Hessian is additive in its first slot. `C²` makes the real formula
`complexHessian_eq` available, and that formula is real bilinear. -/
theorem complexHessian_add_left {f : E → ℂ} {x : E} (hf : ContDiffAt ℝ 2 f x) (v₁ v₂ w : E) :
    complexHessian f x (v₁ + v₂) w = complexHessian f x v₁ w + complexHessian f x v₂ w := by
  rw [complexHessian_eq hf, complexHessian_eq hf, complexHessian_eq hf]
  simp only [smul_add, map_add, _root_.add_apply]
  ring

/-- The complex Hessian is additive in its second slot (uses `C²` as above). -/
theorem complexHessian_add_right {f : E → ℂ} {x : E} (hf : ContDiffAt ℝ 2 f x) (v w₁ w₂ : E) :
    complexHessian f x v (w₁ + w₂) = complexHessian f x v w₁ + complexHessian f x v w₂ := by
  rw [complexHessian_eq hf, complexHessian_eq hf, complexHessian_eq hf]
  simp only [smul_add, map_add]
  ring

/-- The complex Hessian is real homogeneous in its first slot: `H(r v, w) = r H(v, w)`. -/
theorem complexHessian_real_smul_left {f : E → ℂ} {x : E} (hf : ContDiffAt ℝ 2 f x) (r : ℝ)
    (v w : E) : complexHessian f x (r • v) w = r * complexHessian f x v w := by
  rw [complexHessian_eq hf, complexHessian_eq hf, smul_comm Complex.I r v]
  simp only [map_smul, _root_.smul_apply, Complex.real_smul]
  ring

/-- The complex Hessian is real homogeneous in its second slot: `H(v, r w) = r H(v, w)`. -/
theorem complexHessian_real_smul_right {f : E → ℂ} {x : E} (hf : ContDiffAt ℝ 2 f x) (r : ℝ)
    (v w : E) : complexHessian f x v (r • w) = r * complexHessian f x v w := by
  rw [complexHessian_eq hf, complexHessian_eq hf, smul_comm Complex.I r w]
  simp only [map_smul, Complex.real_smul]
  ring

/-- Write `c • v = (Re c) v + (Im c)(i v)`, as real multiples. -/
theorem smul_eq_re_add_im (c : ℂ) (v : E) :
    c • v = c.re • v + c.im • (Complex.I • v) := by
  rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, Complex.re_add_im]

/-- **Complex linearity in the first slot:** `H(c v, w) = c H(v, w)` for `c ∈ ℂ`. Split
`c = a + b i`; real homogeneity and `H(i v, w) = i H(v, w)` (`complexHessian_I_smul_left`)
need `C²`. -/
theorem complexHessian_smul_left {f : E → ℂ} {x : E} (hf : ContDiffAt ℝ 2 f x) (c : ℂ)
    (v w : E) : complexHessian f x (c • v) w = c * complexHessian f x v w := by
  rw [smul_eq_re_add_im, complexHessian_add_left hf, complexHessian_real_smul_left hf,
    complexHessian_real_smul_left hf, complexHessian_I_smul_left hf]
  conv_rhs => rw [← Complex.re_add_im c]
  ring

/-- **Conjugate linearity in the second slot:** `H(v, c w) = c̄ H(v, w)` for `c ∈ ℂ`, from
`H(v, i w) = −i H(v, w)` (`complexHessian_I_smul_right`); `C²` is used there. -/
theorem complexHessian_smul_right {f : E → ℂ} {x : E} (hf : ContDiffAt ℝ 2 f x) (c : ℂ)
    (v w : E) :
    complexHessian f x v (c • w) = (starRingEnd ℂ) c * complexHessian f x v w := by
  rw [smul_eq_re_add_im, complexHessian_add_right hf, complexHessian_real_smul_right hf,
    complexHessian_real_smul_right hf, complexHessian_I_smul_right hf]
  conv_rhs => rw [← Complex.re_add_im c]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- Additivity over a finite sum in the first slot. -/
theorem complexHessian_sum_left {ι : Type*} {f : E → ℂ} {x : E} (hf : ContDiffAt ℝ 2 f x)
    (s : Finset ι) (g : ι → E) (w : E) :
    complexHessian f x (∑ j ∈ s, g j) w = ∑ j ∈ s, complexHessian f x (g j) w :=
  map_sum (AddMonoidHom.mk' (fun v => complexHessian f x v w)
    fun a b => complexHessian_add_left hf a b w) g s

/-- Additivity over a finite sum in the second slot. -/
theorem complexHessian_sum_right {ι : Type*} {f : E → ℂ} {x : E} (hf : ContDiffAt ℝ 2 f x)
    (s : Finset ι) (v : E) (g : ι → E) :
    complexHessian f x v (∑ k ∈ s, g k) = ∑ k ∈ s, complexHessian f x v (g k) :=
  map_sum (AddMonoidHom.mk' (fun w => complexHessian f x v w)
    fun a b => complexHessian_add_right hf v a b) g s

end Sesquilinear

/-- A vector of `ℂⁿ` is the sum of its coordinates times the standard basis:
`v = ∑ⱼ vⱼ eⱼ`. -/
theorem eq_sum_smul_single {n : ℕ} (v : Fin n → ℂ) :
    v = ∑ j, v j • (Pi.single j 1 : Fin n → ℂ) := by
  simp only [FubiniStudyPotential.smul_single_one, Finset.univ_sum_single]

/-- **The complex Hessian in coordinates.** For `f : ℂⁿ → ℂ` of class `C²` at `z`,
`H(v, w) = ∑ⱼ ∑ₖ vⱼ w̄ₖ H(eⱼ, eₖ)`, where `H(eⱼ, eₖ) = ∂²f/∂zⱼ∂z̄ₖ`. The `C²` hypothesis
gives additivity, complex linearity in `v` and conjugate linearity in `w`. -/
theorem complexHessian_eq_sum {n : ℕ} {f : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : ContDiffAt ℝ 2 f z) (v w : Fin n → ℂ) :
    complexHessian f z v w =
      ∑ j : Fin n, ∑ k : Fin n, v j * (starRingEnd ℂ) (w k) *
        complexHessian f z (Pi.single j 1) (Pi.single k 1) := by
  conv_lhs => rw [eq_sum_smul_single v, eq_sum_smul_single w]
  rw [complexHessian_sum_left hf]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [complexHessian_smul_left hf, complexHessian_sum_right hf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [complexHessian_smul_right hf]
  ring

/-- The Fubini–Study potential `log(1 + |y|²)` is smooth, in particular `C²`, at every point:
`1 + |y|² ≥ 1` keeps the logarithm away from `0`. -/
theorem contDiffAt_potential {n : ℕ} (z : Fin n → ℂ) :
    ContDiffAt ℝ 2 (fun y : Fin n → ℂ => Real.log (1 + ∑ i : Fin n, Complex.normSq (y i))) z := by
  have h : ContDiff ℝ 2 fun y : Fin n → ℂ => 1 + ∑ i : Fin n, Complex.normSq (y i) := by
    simp only [Complex.normSq_eq_norm_sq]
    exact contDiff_const.add
      (ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i))
  exact (h.log fun y => (FubiniStudyPotential.one_add_sum_normSq_pos y).ne').contDiffAt

/-- **The complex Hessian of `log(1 + |z|²)` is positive definite.** For `v ≠ 0`,
`Re H(v, v) > 0`. By `complexHessian_eq_sum`, `H(v, v) = ∑ⱼₖ vⱼ v̄ₖ Hⱼₖ = x̄ᵀ H x` with
`x = v̄`, and the matrix `Hⱼₖ = (w δⱼₖ − z̄ⱼ zₖ) / w²` of `complexHessian_log_one_add_normSq` is
positive definite (`RicciFlow.Complex.FubiniStudy.hessian_posDef`). -/
theorem complexHessian_potential_re_pos {n : ℕ} (z v : Fin n → ℂ) (hv : v ≠ 0) :
    0 < (complexHessian
      (fun y : Fin n → ℂ => ((Real.log (1 + ∑ i : Fin n, Complex.normSq (y i)) : ℝ) : ℂ))
        z v v).re := by
  have hf : ContDiffAt ℝ 2
      (fun y : Fin n → ℂ => ((Real.log (1 + ∑ i : Fin n, Complex.normSq (y i)) : ℝ) : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z (contDiffAt_potential z)
  have hP := FubiniStudy.hessian_posDef z
  rw [← FubiniStudyPotential.complexHessian_log_one_add_normSq z,
    Matrix.posDef_iff_dotProduct_mulVec] at hP
  have hx : star v ≠ 0 := by
    intro h
    exact hv (by simpa using congrArg star h)
  have h := hP.2 hx
  rw [complexHessian_eq_sum hf]
  have key : star (star v) ⬝ᵥ ((Matrix.of fun j k : Fin n => complexHessian
      (fun y : Fin n → ℂ => ((Real.log (1 + ∑ i : Fin n, Complex.normSq (y i)) : ℝ) : ℂ)) z
        (Pi.single j 1) (Pi.single k 1)) *ᵥ star v) =
      ∑ j : Fin n, ∑ k : Fin n, v j * (starRingEnd ℂ) (v k) * complexHessian
        (fun y : Fin n → ℂ => ((Real.log (1 + ∑ i : Fin n, Complex.normSq (y i)) : ℝ) : ℂ)) z
          (Pi.single j 1) (Pi.single k 1) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum,
      Pi.star_apply, Complex.star_def, Complex.conj_conj]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [← key]
  exact (Complex.lt_def.mp h).1

/-- **`log(1 + |z|²)` is strictly plurisubharmonic.** For every `z ∈ ℂⁿ` and every real
tangent vector `X ≠ 0`, `(i ∂∂̄ φ)(X, i X) > 0` with `φ = log(1 + |z|²)`: the Fubini–Study
form `ω_FS = i ∂∂̄ φ` is positive. By `leviForm_apply_I_smul` (which uses `φ ∈ C²`,
`contDiffAt_potential`) the left side is `2 Re H(X, X)`, positive by
`complexHessian_potential_re_pos`. -/
theorem leviForm_potential_pos {n : ℕ} (z X : Fin n → ℂ) (hX : X ≠ 0) :
    0 < leviForm (fun y : Fin n → ℂ => Real.log (1 + ∑ i : Fin n, Complex.normSq (y i)))
      z X (Complex.I • X) := by
  rw [leviForm_apply_I_smul (contDiffAt_potential z)]
  have := complexHessian_potential_re_pos z X hX
  positivity

end RicciFlow.Complex.FubiniStudyPsh
