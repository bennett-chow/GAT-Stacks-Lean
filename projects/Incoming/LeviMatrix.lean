/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted work on the two moment estimates in the regular measure normalization.
-/
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Topology.Instances.Matrix
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMetric

/-! # The Hermitian matrix of the real Levi form

Let D be the real Hessian. Average D with its rotation in both slots to get b.
With the convention of complex linearity in the second slot, the Hermitian
pairing is b(v,w) + i b(iv,w). Its real diagonal is the native disc metric.
-/

noncomputable section
open Matrix DifferentialGeometry.PDE.RicciFlow
open scoped Matrix ComplexOrder ContDiff

namespace MMPCheck

section Pairing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private def leviPair (D : E →L[ℝ] E →L[ℝ] ℝ) (v w : E) : ℂ :=
  ⟨(D v w + D (Complex.I • v) (Complex.I • w)) / 2,
    (D (Complex.I • v) w - D v (Complex.I • w)) / 2⟩

private theorem levi_pair_star (D : E →L[ℝ] E →L[ℝ] ℝ) (hs : ∀ v w, D v w = D w v)
    (v w : E) : star (leviPair D v w) = leviPair D w v := by
  apply Complex.ext
  · change (D v w + D (Complex.I • v) (Complex.I • w)) / 2 =
      (D w v + D (Complex.I • w) (Complex.I • v)) / 2
    rw [hs v w, hs (Complex.I • v) (Complex.I • w)]
  · change -((D (Complex.I • v) w - D v (Complex.I • w)) / 2) =
      (D (Complex.I • w) v - D w (Complex.I • v)) / 2
    rw [hs (Complex.I • v) w, hs v (Complex.I • w)]
    ring

private def leviRow (D : E →L[ℝ] E →L[ℝ] ℝ) (v : E) : E →ₗ[ℂ] ℂ where
  toFun := leviPair D v
  map_add' := by
    intro w y
    apply Complex.ext <;>
      simp only [leviPair, Complex.add_re, Complex.add_im, smul_add, map_add] <;> ring
  map_smul' := by
    intro z w
    have hw : z • w = z.re • w + z.im • (Complex.I • w) := by
      conv_lhs => rw [← Complex.re_add_im z]
      rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
    have hi : Complex.I • (z • w) = z.re • (Complex.I • w) - z.im • w := by
      rw [hw, smul_add, smul_comm Complex.I z.re, smul_comm Complex.I z.im,
        ← mul_smul, Complex.I_mul_I, neg_one_smul, smul_neg, sub_eq_add_neg]
    change leviPair D v (z • w) = z * leviPair D v w
    unfold leviPair
    rw [hi, hw]
    apply Complex.ext <;>
      simp only [Complex.mul_re, Complex.mul_im, map_add, map_sub, map_smul, smul_eq_mul] <;>
      ring

private theorem levi_pair_continuous {P : E → ℝ} {x : E} (hP : ContDiffAt ℝ ∞ P x)
    (v w : E) : ContinuousAt (fun z => leviPair (fderiv ℝ (fderiv ℝ P) z) v w) x := by
  have hD : ContinuousAt (fderiv ℝ (fderiv ℝ P)) x :=
    ((hP.fderiv_right (m := 1) (by simp)).fderiv_right (m := 0) (by simp)).continuousAt
  have h (a b : E) : ContinuousAt (fun z => fderiv ℝ (fderiv ℝ P) z a b) x :=
    (hD.clm_apply continuousAt_const).clm_apply continuousAt_const
  have hr := ((h v w).add (h (Complex.I • v) (Complex.I • w))).div_const 2
  have hi := ((h (Complex.I • v) w).sub (h v (Complex.I • w))).div_const 2
  simp only [leviPair, Complex.mk_eq_add_mul_I]
  exact (Complex.continuous_ofReal.continuousAt.comp' hr).add
    ((Complex.continuous_ofReal.continuousAt.comp' hi).mul continuousAt_const)

end Pairing

variable {m : ℕ}

private theorem levi_row_sum (D : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ) →L[ℝ] ℝ)
    (v w : Fin m → ℂ) :
    leviPair D v w = ∑ j, w j * leviPair D v (Pi.single j 1) := by
  let L := leviRow D v
  change L w = ∑ j, w j * L (Pi.single j 1)
  conv_lhs => rw [← Finset.univ_sum_single w, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_eq_mul, ← L.map_smul, ← Pi.single_smul', smul_eq_mul, mul_one]

/-- The matrix of the Levi pairing in the standard complex basis. -/
def leviMatrix (P : (Fin m → ℂ) → ℝ) (x : Fin m → ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j => leviPair (fderiv ℝ (fderiv ℝ P) x) (Pi.single i 1) (Pi.single j 1)

private theorem levi_matrix_pair {P : (Fin m → ℂ) → ℝ} {x : Fin m → ℂ}
    (hs : IsSymmSndFDerivAt ℝ P x) (v w : Fin m → ℂ) :
    star v ⬝ᵥ ((leviMatrix P x) *ᵥ w) = leviPair (fderiv ℝ (fderiv ℝ P) x) v w := by
  let D := fderiv ℝ (fderiv ℝ P) x
  have hrow (i : Fin m) : ((leviMatrix P x) *ᵥ w) i = leviPair D (Pi.single i 1) w := by
    change (∑ j, leviPair D (Pi.single i 1) (Pi.single j 1) * w j) = _
    rw [levi_row_sum D (Pi.single i 1) w]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [← levi_pair_star D hs w v, levi_row_sum D w v, star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply, hrow, star_mul, levi_pair_star D hs, mul_comm]

/-- A smooth strictly positive Levi form gives a continuous ambient metric
matrix at the point. Its real quadratic form has the native normalization. -/
theorem levi_matrix {P : (Fin m → ℂ) → ℝ} {x : Fin m → ℂ} (hP : ContDiffAt ℝ ∞ P x)
    (hp : ∀ v, v ≠ 0 → 0 < nativeDiscLevi P x v) :
    ContinuousAt (leviMatrix P) x ∧ (leviMatrix P x).PosDef ∧
      ∀ v, nativeDiscLevi P x v = (star v ⬝ᵥ ((leviMatrix P x) *ᵥ v)).re := by
  have hs := hP.isSymmSndFDerivAt (by simp)
  have hH : (leviMatrix P x).IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    exact levi_pair_star (fderiv ℝ (fderiv ℝ P) x) hs (Pi.single j 1) (Pi.single i 1)
  have hq (v : Fin m → ℂ) :
      nativeDiscLevi P x v = (star v ⬝ᵥ ((leviMatrix P x) *ᵥ v)).re := by
    rw [levi_matrix_pair hs v v]
    rfl
  refine ⟨?_, PosDef.of_dotProduct_mulVec_pos hH ?_, hq⟩
  · change ContinuousAt (fun z => fun i j => leviMatrix P z i j) x
    exact continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j =>
      levi_pair_continuous hP (Pi.single i 1) (Pi.single j 1)
  · intro v hv
    refine Complex.pos_iff.mpr ⟨?_, (hH.im_star_dotProduct_mulVec_self v).symm⟩
    rw [← hq]
    exact hp v hv

end MMPCheck
end
