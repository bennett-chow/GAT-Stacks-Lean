/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Holomorphic frames and Hermitian metrics: the frame-change algebra

Source: DG Stacks, *Complex Geometry · Holomorphic frames and Hermitian metrics*
(`complex-geometry/holomorphic-vector-bundles/hermitian-bundles.html`, `#transition-cocycle`,
`#frame-change`, `#length-check`, `#metric-gluing`, `#dual-matrix-answer`, `#one-vector`).

At one point of a rank-`r` bundle, a frame is an invertible matrix, a section has a coefficient
column `v`, and a Hermitian metric has the matrix `H_{ab} = h(e_a, e_b)`, conjugate linear in the
first slot, so `h(s, t) = v* H u`. A change of frame `e' = e A` gives `v' = A⁻¹ v` and
`H' = A* H A`. We write `v* H u` as `star v ⬝ᵥ (H *ᵥ u)` and the row `ℓ` acting on `v` as
`ℓ ⬝ᵥ v`.

* `frame_cocycle`: frames `E_i, E_j, E_k` with `E_j = E_i A_ij`, `E_k = E_j A_jk`,
  `E_k = E_i A_ik` and `E_i` invertible satisfy `A_ik = A_ij A_jk`.
* `metric_frame_change`: `(A v')* H (A u') = v'* (A* H A) u'`, the substitution identity behind
  both directions of the gluing check (that a sesquilinear form determines its matrix is not
  restated here).
* `posDef_frame_change`: `A* H A` is positive definite when `H` is and `A` is invertible.
* `dual_norm_bound`, `dual_norm_attained`: for positive definite `H`,
  `|ℓ v|² ≤ (ℓ H⁻¹ ℓ*)(v* H v)`, with equality at `v = H⁻¹ ℓ*`; so the dual squared norm is
  `ℓ H⁻¹ ℓ*`.
* `dual_norm_frame_change`: with `ℓ' = ℓ A` and `H' = A* H A`, `ℓ' H'⁻¹ ℓ'* = ℓ H⁻¹ ℓ*`
  (the hypothesis that `H` is positive definite is the page's setting; the proof does not use it).
* `tautological_length`: on the tautological line over `ℂℙ¹`, with `H_z = 1 + |z|²`,
  `w = 1/z`, `v_w = z v_z`: `H_w |v_w|² = H_z |v_z|²` (at `z = 2`, both are `5` for `v_z = 1`).

Not formalized: smooth dependence on the base point, partitions of unity, and the gluing of
bundles; the statements are pointwise matrix identities.
-/

namespace RicciFlow.Complex.HermitianFrameChange

open Matrix

theorem frame_cocycle :
    ∀ {r : ℕ} (Ei Ej Ek Aij Ajk Aik : Matrix (Fin r) (Fin r) ℂ),
      IsUnit Ei.det → Ej = Ei * Aij → Ek = Ej * Ajk → Ek = Ei * Aik → Aik = Aij * Ajk := by
  intro r Ei Ej Ek Aij Ajk Aik hE h1 h2 h3
  have h : Ei * Aik = Ei * (Aij * Ajk) := by rw [← h3, h2, h1, Matrix.mul_assoc]
  calc Aik = Ei⁻¹ * (Ei * Aik) := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hE, Matrix.one_mul]
    _ = Aij * Ajk := by
        rw [h, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hE, Matrix.one_mul]

theorem metric_frame_change :
    ∀ {r : ℕ} (H A : Matrix (Fin r) (Fin r) ℂ) (v' u' : Fin r → ℂ),
      star (A *ᵥ v') ⬝ᵥ (H *ᵥ (A *ᵥ u')) = star v' ⬝ᵥ ((Aᴴ * H * A) *ᵥ u') := by
  intro r H A v' u'
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, Matrix.mul_assoc]

theorem posDef_frame_change :
    open scoped ComplexOrder in
    ∀ {r : ℕ} (H A : Matrix (Fin r) (Fin r) ℂ),
      H.PosDef → IsUnit A.det → (Aᴴ * H * A).PosDef := by
  intro r H A hH hA
  open scoped ComplexOrder in
  exact hH.conjTranspose_mul_mul_same (Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det A).mpr hA))

theorem dual_norm_bound :
    open scoped ComplexOrder in
    ∀ {r : ℕ} (H : Matrix (Fin r) (Fin r) ℂ), H.PosDef →
      ∀ (ℓ v : Fin r → ℂ),
        Complex.normSq (ℓ ⬝ᵥ v) ≤
          (ℓ ⬝ᵥ (H⁻¹ *ᵥ star ℓ)).re * (star v ⬝ᵥ (H *ᵥ v)).re := by
  intro r H hH ℓ v
  open scoped ComplexOrder in
  have hHi : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit)
  set a := H⁻¹ *ᵥ star ℓ with ha
  have hHa : H *ᵥ a = star ℓ := by rw [ha, Matrix.mulVec_mulVec, hHi, Matrix.one_mulVec]
  have hp : star a ⬝ᵥ (H *ᵥ v) = ℓ ⬝ᵥ v := by
    rw [Matrix.dotProduct_mulVec, ← hH.isHermitian.eq, ← Matrix.star_mulVec, hHa, star_star]
  have hq : star a ⬝ᵥ (H *ᵥ a) = star (ℓ ⬝ᵥ a) := by
    rw [hHa, Matrix.star_dotProduct_star]
  have hcs := hH.star_dotProduct_mulVec_mul_le a v
  simp only [hp, hq] at hcs
  rw [Complex.le_def] at hcs
  have him : (star v ⬝ᵥ (H *ᵥ v)).im = 0 := hH.isHermitian.im_star_dotProduct_mulVec_self v
  have h1 := hcs.1
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, him] at h1
  rw [Complex.normSq_apply]
  linarith

theorem dual_norm_attained :
    open scoped ComplexOrder in
    ∀ {r : ℕ} (H : Matrix (Fin r) (Fin r) ℂ), H.PosDef →
      ∀ ℓ : Fin r → ℂ,
        Complex.normSq (ℓ ⬝ᵥ (H⁻¹ *ᵥ star ℓ)) =
          (ℓ ⬝ᵥ (H⁻¹ *ᵥ star ℓ)).re *
            (star (H⁻¹ *ᵥ star ℓ) ⬝ᵥ (H *ᵥ (H⁻¹ *ᵥ star ℓ))).re := by
  intro r H hH ℓ
  open scoped ComplexOrder in
  have hHi : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit)
  set a := H⁻¹ *ᵥ star ℓ with ha
  have hHa : H *ᵥ a = star ℓ := by rw [ha, Matrix.mulVec_mulVec, hHi, Matrix.one_mulVec]
  have hq : star a ⬝ᵥ (H *ᵥ a) = star (ℓ ⬝ᵥ a) := by
    rw [hHa, Matrix.star_dotProduct_star]
  have him := hH.isHermitian.im_star_dotProduct_mulVec_self a
  rw [hq] at him ⊢
  have h2 : (ℓ ⬝ᵥ a).im = 0 := by simpa using him
  rw [Complex.normSq_apply, Complex.star_def, Complex.conj_re, h2, mul_zero, add_zero]

theorem dual_norm_frame_change :
    open scoped ComplexOrder in
    ∀ {r : ℕ} (H A : Matrix (Fin r) (Fin r) ℂ) (ℓ : Fin r → ℂ),
      H.PosDef → IsUnit A.det →
        (ℓ ᵥ* A) ⬝ᵥ ((Aᴴ * H * A)⁻¹ *ᵥ star (ℓ ᵥ* A)) = ℓ ⬝ᵥ (H⁻¹ *ᵥ star ℓ) := by
  intro r H A ℓ hH hA
  have hAi : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA
  have hAhi : Aᴴ⁻¹ * Aᴴ = 1 :=
    Matrix.nonsing_inv_mul _ (by rw [Matrix.det_conjTranspose]; exact hA.star)
  have hM : A * (A⁻¹ * (H⁻¹ * Aᴴ⁻¹)) * Aᴴ = H⁻¹ := by
    rw [← Matrix.mul_assoc A, hAi, Matrix.one_mul, Matrix.mul_assoc, hAhi, Matrix.mul_one]
  rw [Matrix.star_vecMul, Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hM]

theorem tautological_length :
    ∀ (z vz : ℂ), z ≠ 0 →
      (1 + Complex.normSq (1 / z)) * Complex.normSq (z * vz) =
        (1 + Complex.normSq z) * Complex.normSq vz := by
  intro z vz hz
  have h0 : Complex.normSq z ≠ 0 := (Complex.normSq_pos.mpr hz).ne'
  rw [map_mul, one_div, map_inv₀]
  field_simp
  ring

end RicciFlow.Complex.HermitianFrameChange
