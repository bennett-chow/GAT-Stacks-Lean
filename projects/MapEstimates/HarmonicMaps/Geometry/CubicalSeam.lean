/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Calculus.FacePyramid
import HarmonicMaps.Analysis.Calculus.FaceProjection
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Orthogonal coordinates for two actual adjacent positive cube faces

The exact rotation, face swap, pyramid containment and degree-zero
projection formulas use the original coordinate maps. The swap exchanges
two inserted levels and retains every transverse coordinate literally.
-/

noncomputable section

open Set MeasureTheory
open scoped RealInnerProductSpace

namespace EuclideanSpace

variable {n : ℕ}

private def positiveSeamRotate (x : EuclideanSpace ℝ (Fin (n + 2))) :
    EuclideanSpace ℝ (Fin (n + 2)) :=
  WithLp.toLp 2 (Fin.cons ((x 0 - x 1) / Real.sqrt 2)
    (Fin.cons ((x 0 + x 1) / Real.sqrt 2) (fun i => x i.succ.succ)))

private def positiveSeamUnrotate (x : EuclideanSpace ℝ (Fin (n + 2))) :
    EuclideanSpace ℝ (Fin (n + 2)) :=
  WithLp.toLp 2 (Fin.cons ((x 1 + x 0) / Real.sqrt 2)
    (Fin.cons ((x 1 - x 0) / Real.sqrt 2) (fun i => x i.succ.succ)))

private def positiveSeamLinearEquiv (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 2)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 2)) where
  toFun := positiveSeamRotate
  invFun := positiveSeamUnrotate
  left_inv x := by
    ext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · change ((x 0 + x 1) / Real.sqrt 2 + (x 0 - x 1) / Real.sqrt 2) /
        Real.sqrt 2 = x 0
      rw [← add_div, div_div, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    · change ((x 0 + x 1) / Real.sqrt 2 - (x 0 - x 1) / Real.sqrt 2) /
        Real.sqrt 2 = x 1
      rw [← sub_div, div_div, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    · rfl
  right_inv x := by
    ext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · change ((x 1 + x 0) / Real.sqrt 2 - (x 1 - x 0) / Real.sqrt 2) /
        Real.sqrt 2 = x 0
      rw [← sub_div, div_div, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    · change ((x 1 + x 0) / Real.sqrt 2 + (x 1 - x 0) / Real.sqrt 2) /
        Real.sqrt 2 = x 1
      rw [← add_div, div_div, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    · rfl
  map_add' x y := by
    ext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · change ((x 0 + y 0) - (x 1 + y 1)) / Real.sqrt 2 =
        (x 0 - x 1) / Real.sqrt 2 + (y 0 - y 1) / Real.sqrt 2
      ring
    · change ((x 0 + y 0) + (x 1 + y 1)) / Real.sqrt 2 =
        (x 0 + x 1) / Real.sqrt 2 + (y 0 + y 1) / Real.sqrt 2
      ring
    · rfl
  map_smul' r x := by
    ext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · change (r * x 0 - r * x 1) / Real.sqrt 2 = r * ((x 0 - x 1) / Real.sqrt 2)
      ring
    · change (r * x 0 + r * x 1) / Real.sqrt 2 = r * ((x 0 + x 1) / Real.sqrt 2)
      ring
    · rfl

/-- The first two coordinates are rotated to the unit normal and tangential
coordinates of the positive-face seam. All other coordinates are unchanged. -/
def positiveSeamIsometry (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 2)) where
  toLinearEquiv := positiveSeamLinearEquiv n
  norm_map' x := by
    have hs : ‖positiveSeamRotate x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      simp only [Fin.sum_univ_succ, positiveSeamRotate, PiLp.toLp_apply,
        Fin.cons_zero, Fin.cons_succ, Fin.succ_zero_eq_one]
      rw [div_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    change ‖positiveSeamRotate x‖ = ‖x‖
    nlinarith [norm_nonneg (positiveSeamRotate x), norm_nonneg x]

/-- The actual orthogonal normal coordinate, in the product form required
by the local flat-interface pasting theorem. -/
def positiveSeamCoordinates (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 2)) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin (n + 1)) :=
  (positiveSeamIsometry n).toContinuousLinearEquiv.trans (finSuccEquivProd (n + 1))

/-- The orthogonal seam chart preserves actual Euclidean volume. -/
theorem measurePreserving_positiveSeamCoordinates (n : ℕ) :
    MeasurePreserving (positiveSeamCoordinates n) :=
  (measurePreserving_finSuccEquivProd (n + 1)).comp (positiveSeamIsometry n).measurePreserving

/-- The actual physical point at signed unit-normal depth q. -/
def positiveSeamPoint (q : ℝ) (y : ℝ × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + 2)) :=
  (positiveSeamCoordinates n).symm (q, (finSuccEquivProd n).symm y)

/-- Physical coordinates of the actual normal slice. -/
theorem finSuccEquivProd_positiveSeamPoint (q : ℝ)
    (y : ℝ × EuclideanSpace ℝ (Fin n)) :
    finSuccEquivProd (n + 1) (positiveSeamPoint q y) =
      ((y.1 + q) / Real.sqrt 2,
        (finSuccEquivProd n).symm ((y.1 - q) / Real.sqrt 2, y.2)) := by
  apply Prod.ext
  · rfl
  · apply (finSuccEquivProd n).injective
    apply Prod.ext
    · rfl
    · rfl

private theorem faceProjection_positiveSeamPoint
    {h q : ℝ} {y : ℝ × EuclideanSpace ℝ (Fin n)} (hyq : y.1 + q ≠ 0) :
    finSuccEquivProd n (faceProjection h (positiveSeamPoint q y)) =
      (h - 2 * h * q / (y.1 + q),
        (Real.sqrt 2 * h / (y.1 + q)) • y.2) := by
  have hr : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hp := finSuccEquivProd_positiveSeamPoint q y
  have hx0 : positiveSeamPoint q y 0 = (y.1 + q) / Real.sqrt 2 :=
    congrArg Prod.fst hp
  change finSuccEquivProd n ((h / positiveSeamPoint q y 0) •
    (finSuccEquivProd (n + 1) (positiveSeamPoint q y)).2) = _
  rw [hx0, hp, map_smul, (finSuccEquivProd n).apply_symm_apply]
  apply Prod.ext
  · change (h / ((y.1 + q) / Real.sqrt 2)) * ((y.1 - q) / Real.sqrt 2) = _
    field_simp [hyq, hr]
    ring
  · change (h / ((y.1 + q) / Real.sqrt 2)) • y.2 = _
    congr 1
    field_simp [hyq, hr]

/-- The positive-depth normal slice lies in the genuine first-face pyramid
whenever the tangential patch and depth satisfy the strict outer margin. -/
theorem positiveSeamPoint_mem_first_facePyramid
    {h a b q : ℝ} (hh : 0 < h) (ha : 0 < a)
    (hq : 0 < q) (hqm : q < Real.sqrt 2 * h - b)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hstar : StarConvex ℝ 0 S)
    (hS : S ⊆ {z : EuclideanSpace ℝ (Fin n) | ∀ i, |z i| < h})
    {y : ℝ × EuclideanSpace ℝ (Fin n)}
    (hy : y.1 ∈ Ioo a b ∧ (Real.sqrt 2 * h / y.1) • y.2 ∈ S) :
    finSuccEquivProd (n + 1) (positiveSeamPoint q y) ∈
      facePyramid h {w : EuclideanSpace ℝ (Fin (n + 1)) | ∀ i, |w i| < h} := by
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hy0 : 0 < y.1 := ha.trans hy.1.1
  have hyq : 0 < y.1 + q := by linarith
  have hproj := faceProjection_positiveSeamPoint (h := h) hyq.ne'
  have hfirst : 0 < (y.1 + q) / Real.sqrt 2 := div_pos hyq hs
  have hupper : (y.1 + q) / Real.sqrt 2 < h := by
    apply (div_lt_iff₀ hs).mpr
    nlinarith [hy.1.2]
  have hw : (Real.sqrt 2 * h / (y.1 + q)) • y.2 ∈ S := by
    have ht0 : 0 ≤ y.1 / (y.1 + q) := div_nonneg hy0.le hyq.le
    have ht1 : y.1 / (y.1 + q) ≤ 1 := (div_le_one hyq).mpr (by linarith)
    have hmem := hstar.smul_mem hy.2 ht0 ht1
    have heq : (y.1 / (y.1 + q)) • ((Real.sqrt 2 * h / y.1) • y.2) =
        (Real.sqrt 2 * h / (y.1 + q)) • y.2 := by
      rw [smul_smul]
      congr 1
      field_simp [hy0.ne', hyq.ne']
    rwa [heq] at hmem
  refine ⟨?_, ?_, ?_⟩
  · simpa only [finSuccEquivProd_positiveSeamPoint] using hfirst
  · simpa only [finSuccEquivProd_positiveSeamPoint] using hupper
  · change ∀ i, |faceProjection h (positiveSeamPoint q y) i| < h
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · have hzero := congrArg Prod.fst hproj
      change faceProjection h (positiveSeamPoint q y) 0 =
        h - 2 * h * q / (y.1 + q) at hzero
      rw [hzero]
      have hv0 : 0 < 2 * h * q / (y.1 + q) := by positivity
      have hv2 : 2 * h * q / (y.1 + q) < 2 * h := by
        apply (div_lt_iff₀ hyq).mpr
        nlinarith
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    · have htail := congrArg (fun p : ℝ × EuclideanSpace ℝ (Fin n) => p.2 j) hproj
      change faceProjection h (positiveSeamPoint q y) j.succ =
        ((Real.sqrt 2 * h / (y.1 + q)) • y.2) j at htail
      rw [htail]
      exact hS hw j

/-- The actual first-face degree-zero extension has exactly the transformed
normal-slice formula used by the analytic seam-trace theorem. -/
theorem degreeZero_positiveSeamPoint_eq
    {F : Type*} (φ : EuclideanSpace ℝ (Fin (n + 1)) → F)
    {h q : ℝ} {y : ℝ × EuclideanSpace ℝ (Fin n)} (hyq : y.1 + q ≠ 0) :
    φ (faceProjection h (positiveSeamPoint q y)) =
      φ ((finSuccEquivProd n).symm
        (h - 2 * h * q / (y.1 + q), (Real.sqrt 2 * h / (y.1 + q)) • y.2)) := by
  congr 1
  exact (finSuccEquivProd n).injective
    ((faceProjection_positiveSeamPoint (h := h) hyq).trans
      ((finSuccEquivProd n).apply_symm_apply _).symm)

/-- Exchange the two positive coordinate faces, preserving Euclidean geometry. -/
def positiveFaceSwap (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 2)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap 0 1)

/-- Swapping the faces reverses the signed unit normal and preserves the
same tangential seam point. -/
theorem positiveFaceSwap_positiveSeamPoint (q : ℝ)
    (y : ℝ × EuclideanSpace ℝ (Fin n)) :
    positiveFaceSwap n (positiveSeamPoint q y) = positiveSeamPoint (-q) y := by
  ext i
  change positiveSeamPoint q y ((Equiv.swap (0 : Fin (n + 2)) 1).symm i) = _
  rw [Equiv.symm_swap]
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
  · rw [Equiv.swap_apply_left]
    change (y.1 - q) / Real.sqrt 2 = (y.1 + -q) / Real.sqrt 2
    ring
  · rw [Fin.succ_zero_eq_one, Equiv.swap_apply_right]
    change (y.1 + q) / Real.sqrt 2 = (y.1 - -q) / Real.sqrt 2
    ring
  · have hk0 : k.succ.succ ≠ (0 : Fin (n + 2)) := Fin.succ_ne_zero _
    have hk1 : k.succ.succ ≠ (1 : Fin (n + 2)) := by
      rw [← Fin.succ_zero_eq_one]
      exact (Fin.succ_injective _).ne (Fin.succ_ne_zero k)
    rw [Equiv.swap_apply_of_ne_of_ne hk0 hk1]
    rfl

/-- The negative-depth normal slice is in the actual second-face pyramid,
written in its own coordinate ordering. -/
theorem positiveSeamPoint_mem_second_facePyramid
    {h a b q : ℝ} (hh : 0 < h) (ha : 0 < a)
    (hq : 0 < q) (hqm : q < Real.sqrt 2 * h - b)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hstar : StarConvex ℝ 0 S)
    (hS : S ⊆ {z : EuclideanSpace ℝ (Fin n) | ∀ i, |z i| < h})
    {y : ℝ × EuclideanSpace ℝ (Fin n)}
    (hy : y.1 ∈ Ioo a b ∧ (Real.sqrt 2 * h / y.1) • y.2 ∈ S) :
    finSuccEquivProd (n + 1) (positiveFaceSwap n (positiveSeamPoint (-q) y)) ∈
      facePyramid h {w : EuclideanSpace ℝ (Fin (n + 1)) | ∀ i, |w i| < h} := by
  rw [positiveFaceSwap_positiveSeamPoint, neg_neg]
  exact positiveSeamPoint_mem_first_facePyramid hh ha hq hqm hstar hS hy

/-- The second-face extension has the same transformed inward-normal formula
with its own actual face datum; the common trace is not assumed here. -/
theorem degreeZero_positiveSeamPoint_second_eq
    {F : Type*} (φ : EuclideanSpace ℝ (Fin (n + 1)) → F)
    {h q : ℝ} {y : ℝ × EuclideanSpace ℝ (Fin n)} (hyq : y.1 + q ≠ 0) :
    φ (faceProjection h (positiveFaceSwap n (positiveSeamPoint (-q) y))) =
      φ ((finSuccEquivProd n).symm
        (h - 2 * h * q / (y.1 + q), (Real.sqrt 2 * h / (y.1 + q)) • y.2)) := by
  rw [positiveFaceSwap_positiveSeamPoint, neg_neg]
  exact degreeZero_positiveSeamPoint_eq φ hyq

end EuclideanSpace
end

noncomputable section

open Set

namespace MeasureTheory

variable {n : ℕ}

/-- A finite seam patch, away from the vertex and the outer face edge. -/
def cubicalSeamPatch (a b c : ℝ) (S : Set (EuclideanSpace ℝ (Fin n))) :
    Set (ℝ × EuclideanSpace ℝ (Fin n)) :=
  {x | x.1 ∈ Ioo a b ∧ (c / x.1) • x.2 ∈ S}

end MeasureTheory
end

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace EuclideanSpace

/-- The existing positive face swap exchanges the two inserted levels and
preserves every transverse coordinate exactly. -/
theorem positiveFaceSwap_insert_pair {d : ℕ} (a b : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    positiveFaceSwap d ((finSuccEquivProd (d + 1)).symm
      (b, (finSuccEquivProd d).symm (a, z))) =
      (finSuccEquivProd (d + 1)).symm (a, (finSuccEquivProd d).symm (b, z)) := by
  ext i
  change ((finSuccEquivProd (d + 1)).symm (b, (finSuccEquivProd d).symm (a, z)))
    ((Equiv.swap (0 : Fin (d + 2)) 1).symm i) = _
  rw [Equiv.symm_swap]
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
  · rw [Equiv.swap_apply_left]
    rfl
  · rw [Fin.succ_zero_eq_one, Equiv.swap_apply_right]
    rfl
  · have hk0 : k.succ.succ ≠ (0 : Fin (d + 2)) := Fin.succ_ne_zero _
    have hk1 : k.succ.succ ≠ (1 : Fin (d + 2)) := by
      rw [← Fin.succ_zero_eq_one]
      exact (Fin.succ_injective _).ne (Fin.succ_ne_zero k)
    rw [Equiv.swap_apply_of_ne_of_ne hk0 hk1]
    rfl

end EuclideanSpace
end
