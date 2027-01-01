/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.CubicalSeam
import HarmonicMaps.Analysis.InnerProductSpace.CoordinateTail
import HarmonicMaps.Analysis.Calculus.FaceProjection
import Mathlib.Analysis.Normed.Lp.PiLp
import HarmonicMaps.Analysis.Calculus.FacePyramid
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Data.Finset.Max
import Mathlib.Analysis.Normed.Affine.Isometry


/-!
# Actual signed cube faces and regular seam neighborhoods

Fixed face charts, pair-frame transitions, the literal radial projection and
the strict-face partition are constructed from signed permutations. Their
actual inverse signed basis is unchanged by translating the origin.
-/

noncomputable section

open Set MeasureTheory

namespace EuclideanSpace

variable {n : ℕ}

private def pairPermutation (i j : Fin (n + 2)) : Equiv.Perm (Fin (n + 2)) :=
  (Equiv.swap i 0).trans (Equiv.swap ((Equiv.swap i 0) j) 1)

private theorem pairPermutation_first {i j : Fin (n + 2)} (hij : i ≠ j) :
    pairPermutation i j i = 0 := by
  have hj0 : (Equiv.swap i 0) j ≠ 0 := by
    intro h
    have he : (Equiv.swap i 0) j = (Equiv.swap i 0) i := by
      simpa only [Equiv.swap_apply_left] using h
    exact hij ((Equiv.swap i 0).injective he).symm
  change (Equiv.swap ((Equiv.swap i 0) j) 1) ((Equiv.swap i 0) i) = 0
  rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hj0.symm (by norm_num)]

private theorem pairPermutation_second (i j : Fin (n + 2)) :
    pairPermutation i j j = 1 := by
  exact Equiv.swap_apply_left _ _

private def pairReflections (negI negJ : Bool) :
    EuclideanSpace ℝ (Fin (n + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 2)) :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun k =>
    if k = 0 then (if negI then LinearIsometryEquiv.neg ℝ else .refl ℝ ℝ)
    else if k = 1 then (if negJ then LinearIsometryEquiv.neg ℝ else .refl ℝ ℝ)
    else .refl ℝ ℝ)

/-- The actual signed coordinate pair is sent to positive coordinates 0 and 1.
The Boolean flags indicate reflection of the respective selected coordinate. -/
def signedPairChart (i j : Fin (n + 2)) (negI negJ : Bool) :
    EuclideanSpace ℝ (Fin (n + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 2)) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (pairPermutation i j)).trans
    (pairReflections negI negJ)

/-- First signed coordinate of the constructed chart. -/
theorem signedPairChart_apply_zero {i j : Fin (n + 2)} (hij : i ≠ j)
    (negI negJ : Bool) (x : EuclideanSpace ℝ (Fin (n + 2))) :
    signedPairChart i j negI negJ x 0 = if negI then -x i else x i := by
  have hi : (pairPermutation i j).symm 0 = i :=
    (pairPermutation i j).symm_apply_eq.mpr (pairPermutation_first hij).symm
  change (if (0 : Fin (n + 2)) = 0 then
      (if negI then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)
    else if (0 : Fin (n + 2)) = 1 then
      (if negJ then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)
    else LinearIsometryEquiv.refl ℝ ℝ) (x ((pairPermutation i j).symm 0)) = _
  rw [hi, ite_eq_left rfl]
  cases negI <;> rfl

/-- Second signed coordinate of the constructed chart. -/
theorem signedPairChart_apply_one (i j : Fin (n + 2))
    (negI negJ : Bool) (x : EuclideanSpace ℝ (Fin (n + 2))) :
    signedPairChart i j negI negJ x 1 = if negJ then -x j else x j := by
  have hj : (pairPermutation i j).symm 1 = j :=
    (pairPermutation i j).symm_apply_eq.mpr (pairPermutation_second i j).symm
  change (if (1 : Fin (n + 2)) = 0 then
      (if negI then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)
    else if (1 : Fin (n + 2)) = 1 then
      (if negJ then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)
    else LinearIsometryEquiv.refl ℝ ℝ) (x ((pairPermutation i j).symm 1)) = _
  rw [hj, ite_eq_right (by norm_num), ite_eq_left rfl]
  cases negJ <;> rfl

private theorem signedPairChart_abs_apply (i j : Fin (n + 2))
    (negI negJ : Bool) (x : EuclideanSpace ℝ (Fin (n + 2))) (k : Fin (n + 2)) :
    |signedPairChart i j negI negJ x k| = |x ((pairPermutation i j).symm k)| := by
  change |(if k = 0 then
      (if negI then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)
    else if k = 1 then
      (if negJ then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)
    else LinearIsometryEquiv.refl ℝ ℝ) (x ((pairPermutation i j).symm k))| = _
  split_ifs <;> simp only [LinearIsometryEquiv.coe_neg, LinearIsometryEquiv.coe_refl, id_eq,
    abs_neg]

/-- Preserve the cube's coordinate supremum norm, as well as the Euclidean norm. -/
theorem norm_ofLp_signedPairChart (i j : Fin (n + 2)) (negI negJ : Bool)
    (x : EuclideanSpace ℝ (Fin (n + 2))) :
    ‖(signedPairChart i j negI negJ x).ofLp‖ = ‖x.ofLp‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg x.ofLp)).mpr
    intro k
    rw [Real.norm_eq_abs, signedPairChart_abs_apply]
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm x.ofLp
      ((pairPermutation i j).symm k)
  · apply (pi_norm_le_iff_of_nonneg
      (norm_nonneg (signedPairChart i j negI negJ x).ofLp)).mpr
    intro k
    have h := norm_le_pi_norm (signedPairChart i j negI negJ x).ofLp
      (pairPermutation i j k)
    simpa only [Real.norm_eq_abs, signedPairChart_abs_apply,
      Equiv.symm_apply_apply] using h

/-- The actual signed chart preserves each open coordinate cube. -/
theorem signedPairChart_mem_openCube_iff (i j : Fin (n + 2)) (negI negJ : Bool)
    (h : ℝ) (x : EuclideanSpace ℝ (Fin (n + 2))) :
    (∀ k, |signedPairChart i j negI negJ x k| < h) ↔ ∀ k, |x k| < h := by
  constructor
  · intro hx k
    have hk := hx (pairPermutation i j k)
    simpa only [signedPairChart_abs_apply, Equiv.symm_apply_apply] using hk
  · intro hx k
    rw [signedPairChart_abs_apply]
    exact hx _

/-- The literal cube radial projection, with a fixed boundary value at the center. -/
def cubeRadialProjection (h : ℝ) (x : EuclideanSpace ℝ (Fin (n + 2))) :
    EuclideanSpace ℝ (Fin (n + 2)) :=
  if x = 0 then h • EuclideanSpace.single 0 1 else (h / ‖x.ofLp‖) • x

/-- Away from the center, a signed chart commutes with the actual cube projection.
The center convention is deliberately not asserted to be chart invariant. -/
theorem signedPairChart_cubeRadialProjection (i j : Fin (n + 2))
    (negI negJ : Bool) (h : ℝ) (x : EuclideanSpace ℝ (Fin (n + 2))) (hx : x ≠ 0) :
    signedPairChart i j negI negJ (cubeRadialProjection h x) =
      cubeRadialProjection h (signedPairChart i j negI negJ x) := by
  have hAx : signedPairChart i j negI negJ x ≠ 0 := by
    intro h0
    apply hx
    exact (signedPairChart i j negI negJ).injective (h0.trans (map_zero _).symm)
  simp only [cubeRadialProjection, ite_eq_right hx, ite_eq_right hAx, map_smul,
    norm_ofLp_signedPairChart]

end EuclideanSpace
end

noncomputable section

open Set MeasureTheory

namespace EuclideanSpace

variable {n : ℕ}

/-- On a positive maximizing coordinate, radial projection is the actual face
insertion, including points where a second coordinate has the same maximum. -/
theorem cubeRadialProjection_eq_firstFace {h : ℝ}
    {x : EuclideanSpace ℝ (Fin (n + 2))} (hx : 0 < x 0)
    (hmax : ∀ i, |x i| ≤ x 0) :
    cubeRadialProjection h x =
      (finSuccEquivProd (n + 1)).symm (h, faceProjection h x) := by
  have hn : ‖x.ofLp‖ = x 0 := by
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonneg hx.le).mpr (fun i => by
        simpa only [Real.norm_eq_abs] using hmax i)
    · simpa only [Real.norm_eq_abs, abs_of_pos hx] using norm_le_pi_norm x.ofLp 0
  have hne : x ≠ 0 := by
    intro he
    have hz := congrArg (fun z : EuclideanSpace ℝ (Fin (n + 2)) => z 0) he
    change x 0 = 0 at hz
    exact hx.ne' hz
  rw [cubeRadialProjection, ite_eq_right hne, hn]
  apply (finSuccEquivProd (n + 1)).injective
  rw [map_smul, ContinuousLinearEquiv.apply_symm_apply]
  apply Prod.ext
  · change (h / x 0) * x 0 = h
    exact div_mul_cancel₀ h hx.ne'
  · rfl

/-- The strict first-face pyramid has first coordinate equal to its cube
supremum norm; hence the actual radial and face projections coincide. -/
theorem cubeRadialProjection_eq_firstFace_of_mem_facePyramid {h : ℝ} (hh : 0 < h)
    {x : EuclideanSpace ℝ (Fin (n + 2))}
    (hx : finSuccEquivProd (n + 1) x ∈
      facePyramid h {w : EuclideanSpace ℝ (Fin (n + 1)) | ∀ i, |w i| < h}) :
    cubeRadialProjection h x =
      (finSuccEquivProd (n + 1)).symm (h, faceProjection h x) := by
  have hx0 : 0 < x 0 := hx.1
  apply cubeRadialProjection_eq_firstFace hx0
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact (abs_of_pos hx0).le
  · have hj := hx.2.2 j
    change |(h / x 0) * x j.succ| < h at hj
    rw [abs_mul, abs_of_pos (div_pos hh hx0)] at hj
    have hhx : h / x 0 * x 0 = h := div_mul_cancel₀ h hx0.ne'
    have hlt : |x j.succ| < x 0 := by
      apply (mul_lt_mul_iff_right₀ (div_pos hh hx0)).mp
      simpa only [hhx] using hj
    exact hlt.le

private theorem norm_ofLp_positiveFaceSwap (x : EuclideanSpace ℝ (Fin (n + 2))) :
    ‖(positiveFaceSwap n x).ofLp‖ = ‖x.ofLp‖ := by
  let p : Equiv.Perm (Fin (n + 2)) := Equiv.swap 0 1
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg x.ofLp)).mpr
    intro i
    change ‖x (p.symm i)‖ ≤ ‖x.ofLp‖
    exact norm_le_pi_norm x.ofLp _
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (positiveFaceSwap n x).ofLp)).mpr
    intro i
    have hi := norm_le_pi_norm (positiveFaceSwap n x).ofLp (p i)
    change ‖x (p.symm (p i))‖ ≤ ‖(positiveFaceSwap n x).ofLp‖ at hi
    simpa only [Equiv.symm_apply_apply] using hi

/-- The unsigned face swap also commutes with the cube projection off its
center, so both face formulas represent one literal boundary radial map. -/
theorem positiveFaceSwap_cubeRadialProjection (h : ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 2))) (hx : x ≠ 0) :
    positiveFaceSwap n (cubeRadialProjection h x) =
      cubeRadialProjection h (positiveFaceSwap n x) := by
  have hsx : positiveFaceSwap n x ≠ 0 := by
    intro he
    apply hx
    exact (positiveFaceSwap n).injective (he.trans (map_zero _).symm)
  simp only [cubeRadialProjection, ite_eq_right hx, ite_eq_right hsx, map_smul,
    norm_ofLp_positiveFaceSwap]

/-- A single total boundary function restricts to the exact first-face datum
in any constructed signed-pair frame. -/
theorem signed_firstFace_radial_agreement
    (i j : Fin (n + 2)) (negI negJ : Bool) {h : ℝ} (hh : 0 < h)
    (Φ : EuclideanSpace ℝ (Fin (n + 2)) → ℝ)
    {x : EuclideanSpace ℝ (Fin (n + 2))}
    (hx : finSuccEquivProd (n + 1) (signedPairChart i j negI negJ x) ∈
      facePyramid h {w : EuclideanSpace ℝ (Fin (n + 1)) | ∀ k, |w k| < h}) :
    Φ ((signedPairChart i j negI negJ).symm
      ((finSuccEquivProd (n + 1)).symm
        (h, faceProjection h (signedPairChart i j negI negJ x)))) =
      Φ (cubeRadialProjection h x) := by
  let A := signedPairChart i j negI negJ
  have hAx : A x ≠ 0 := by
    intro he
    have hz := congrArg (fun z : EuclideanSpace ℝ (Fin (n + 2)) => z 0) he
    have hp : 0 < A x 0 := hx.1
    change A x 0 = 0 at hz
    exact hp.ne' hz
  have hx0 : x ≠ 0 := fun he => hAx (by rw [he, map_zero])
  rw [← cubeRadialProjection_eq_firstFace_of_mem_facePyramid hh hx,
    ← signedPairChart_cubeRadialProjection i j negI negJ h x hx0]
  rw [LinearIsometryEquiv.symm_apply_apply]

private theorem positiveFaceSwap_involutive (x : EuclideanSpace ℝ (Fin (n + 2))) :
    positiveFaceSwap n (positiveFaceSwap n x) = x := by
  ext k
  change x ((Equiv.swap (0 : Fin (n + 2)) 1).symm
    ((Equiv.swap (0 : Fin (n + 2)) 1).symm k)) = x k
  rw [Equiv.symm_swap, Equiv.swap_apply_self]

/-- The second face uses the same boundary map and the same cube projection,
with its own genuine face coordinates. -/
theorem signed_secondFace_radial_agreement
    (i j : Fin (n + 2)) (negI negJ : Bool) {h : ℝ} (hh : 0 < h)
    (Φ : EuclideanSpace ℝ (Fin (n + 2)) → ℝ)
    {x : EuclideanSpace ℝ (Fin (n + 2))}
    (hx : finSuccEquivProd (n + 1)
        (positiveFaceSwap n (signedPairChart i j negI negJ x)) ∈
      facePyramid h {w : EuclideanSpace ℝ (Fin (n + 1)) | ∀ k, |w k| < h}) :
    Φ ((signedPairChart i j negI negJ).symm (positiveFaceSwap n
      ((finSuccEquivProd (n + 1)).symm
        (h, faceProjection h (positiveFaceSwap n (signedPairChart i j negI negJ x)))))) =
      Φ (cubeRadialProjection h x) := by
  let A := signedPairChart i j negI negJ
  have hAx : A x ≠ 0 := by
    intro he
    have hp : 0 < positiveFaceSwap n (A x) 0 := hx.1
    rw [he, map_zero] at hp
    exact (lt_irrefl 0) hp
  have hx0 : x ≠ 0 := fun he => hAx (by rw [he, map_zero])
  rw [← cubeRadialProjection_eq_firstFace_of_mem_facePyramid hh hx,
    ← positiveFaceSwap_cubeRadialProjection h (A x) hAx,
    positiveFaceSwap_involutive,
    ← signedPairChart_cubeRadialProjection i j negI negJ h x hx0,
    LinearIsometryEquiv.symm_apply_apply]

end EuclideanSpace
end

noncomputable section

namespace EuclideanSpace

variable {n : ℕ}

private def fixedFaceCompanion (i : Fin (n + 2)) : Fin (n + 2) :=
  if i = 0 then 1 else 0

private theorem ne_fixedFaceCompanion (i : Fin (n + 2)) : i ≠ fixedFaceCompanion i := by
  by_cases hi : i = 0
  · simp only [fixedFaceCompanion, hi]
    norm_num
  · simpa only [fixedFaceCompanion, ite_eq_right hi] using hi

/-- One fixed chart for each signed coordinate face, independent of its neighbor. -/
def fixedSignedFaceChart (i : Fin (n + 2)) (negI : Bool) :
    EuclideanSpace ℝ (Fin (n + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 2)) :=
  signedPairChart i (fixedFaceCompanion i) negI false

theorem fixedSignedFaceChart_apply_zero (i : Fin (n + 2)) (negI : Bool)
    (x : EuclideanSpace ℝ (Fin (n + 2))) :
    fixedSignedFaceChart i negI x 0 = if negI then -x i else x i :=
  signedPairChart_apply_zero (ne_fixedFaceCompanion i) negI false x

theorem norm_ofLp_fixedSignedFaceChart (i : Fin (n + 2)) (negI : Bool)
    (x : EuclideanSpace ℝ (Fin (n + 2))) :
    ‖(fixedSignedFaceChart i negI x).ofLp‖ = ‖x.ofLp‖ :=
  norm_ofLp_signedPairChart i (fixedFaceCompanion i) negI false x

private theorem norm_ofLp_signedPairChart_symm (i j : Fin (n + 2))
    (negI negJ : Bool) (x : EuclideanSpace ℝ (Fin (n + 2))) :
    ‖((signedPairChart i j negI negJ).symm x).ofLp‖ = ‖x.ofLp‖ := by
  have he := norm_ofLp_signedPairChart i j negI negJ
    ((signedPairChart i j negI negJ).symm x)
  rw [LinearIsometryEquiv.apply_symm_apply] at he
  exact he.symm

private def firstFaceFrameChange (i j : Fin (n + 2)) (negI negJ : Bool) :
    EuclideanSpace ℝ (Fin (n + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 2)) :=
  (signedPairChart i j negI negJ).symm.trans (fixedSignedFaceChart i negI)

private theorem firstFaceFrameChange_first {i j : Fin (n + 2)} (hij : i ≠ j)
    (negI negJ : Bool) (x : EuclideanSpace ℝ (Fin (n + 2))) :
    firstFaceFrameChange i j negI negJ x 0 = x 0 := by
  simp only [firstFaceFrameChange, LinearIsometryEquiv.trans_apply]
  rw [fixedSignedFaceChart_apply_zero,
    ← signedPairChart_apply_zero hij negI negJ, LinearIsometryEquiv.apply_symm_apply]

private def secondFaceFrameChange (i j : Fin (n + 2)) (negI negJ : Bool) :
    EuclideanSpace ℝ (Fin (n + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 2)) :=
  (positiveFaceSwap n).trans
    ((signedPairChart i j negI negJ).symm.trans (fixedSignedFaceChart j negJ))

private theorem secondFaceFrameChange_first (i j : Fin (n + 2))
    (negI negJ : Bool) (x : EuclideanSpace ℝ (Fin (n + 2))) :
    secondFaceFrameChange i j negI negJ x 0 = x 0 := by
  simp only [secondFaceFrameChange, LinearIsometryEquiv.trans_apply]
  rw [fixedSignedFaceChart_apply_zero,
    ← signedPairChart_apply_one i j negI negJ, LinearIsometryEquiv.apply_symm_apply]
  change x ((Equiv.swap (0 : Fin (n + 2)) 1).symm 1) = x 0
  rw [Equiv.symm_swap, Equiv.swap_apply_right]

-- Keep the dimension conversion abstract: unfolding a concrete signed chart while
-- unifying the first-coordinate predicate is unnecessarily expensive.
private def fixedFaceTail
    (A : EuclideanSpace ℝ (Fin (n + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 2)))
    (hA : ∀ x, A x 0 = x 0) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  tailIsometryOfPreservesFirst (d := n + 1) A (by intro x; exact hA x)

private theorem fixedFaceTail_insert
    (A : EuclideanSpace ℝ (Fin (n + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 2)))
    (hA : ∀ x, A x 0 = x 0) (h : ℝ)
    (y : EuclideanSpace ℝ (Fin (n + 1))) :
    A ((finSuccEquivProd (n + 1)).symm (h, y)) =
      (finSuccEquivProd (n + 1)).symm (h, fixedFaceTail A hA y) :=
  apply_insert_tailIsometryOfPreservesFirst (d := n + 1) A
    (by intro x; exact hA x) h y

private theorem fixedFaceTail_mem_openCube_iff
    (A : EuclideanSpace ℝ (Fin (n + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 2)))
    (hA : ∀ x, A x 0 = x 0)
    (hcube : ∀ x, ‖(A x).ofLp‖ = ‖x.ofLp‖) {h : ℝ} (hh : 0 < h)
    (y : EuclideanSpace ℝ (Fin (n + 1))) :
    (∀ k, |fixedFaceTail A hA y k| < h) ↔ ∀ k, |y k| < h :=
  tailIsometryOfPreservesFirst_mem_openCube_iff (d := n + 1) A
    (by intro x; exact hA x) hcube hh y

/-- Actual tail reordering from the pair frame to the fixed first-face chart. -/
def signedPairFirstFaceTail {i j : Fin (n + 2)} (hij : i ≠ j) (negI negJ : Bool) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  fixedFaceTail (firstFaceFrameChange i j negI negJ)
    (by intro x; exact firstFaceFrameChange_first hij negI negJ x)

/-- Actual tail reordering from the second-face pair frame to its fixed chart. -/
def signedPairSecondFaceTail (i j : Fin (n + 2)) (negI negJ : Bool) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  fixedFaceTail (secondFaceFrameChange i j negI negJ)
    (by intro x; exact secondFaceFrameChange_first i j negI negJ x)

/-- The same physical first-face point in its two actual coordinate orderings. -/
theorem signedPairFirstFaceTail_insert {i j : Fin (n + 2)} (hij : i ≠ j)
    (negI negJ : Bool) (h : ℝ) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    (signedPairChart i j negI negJ).symm ((finSuccEquivProd (n + 1)).symm (h, y)) =
      (fixedSignedFaceChart i negI).symm ((finSuccEquivProd (n + 1)).symm
        (h, signedPairFirstFaceTail hij negI negJ y)) := by
  apply (fixedSignedFaceChart i negI).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  have hblock := fixedFaceTail_insert (firstFaceFrameChange i j negI negJ)
    (by intro x; exact firstFaceFrameChange_first hij negI negJ x) h y
  simpa only [firstFaceFrameChange, LinearIsometryEquiv.trans_apply,
    signedPairFirstFaceTail] using hblock

/-- The same physical second-face point, with the actual positive-face swap. -/
theorem signedPairSecondFaceTail_insert (i j : Fin (n + 2))
    (negI negJ : Bool) (h : ℝ) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    (signedPairChart i j negI negJ).symm
        (positiveFaceSwap n ((finSuccEquivProd (n + 1)).symm (h, y))) =
      (fixedSignedFaceChart j negJ).symm ((finSuccEquivProd (n + 1)).symm
        (h, signedPairSecondFaceTail i j negI negJ y)) := by
  apply (fixedSignedFaceChart j negJ).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  have hblock := fixedFaceTail_insert (secondFaceFrameChange i j negI negJ)
    (by intro x; exact secondFaceFrameChange_first i j negI negJ x) h y
  simpa only [secondFaceFrameChange, LinearIsometryEquiv.trans_apply,
    signedPairSecondFaceTail] using hblock

private theorem firstFaceFrameChange_supNorm (i j : Fin (n + 2)) (negI negJ : Bool)
    (x : EuclideanSpace ℝ (Fin (n + 2))) :
    ‖(firstFaceFrameChange i j negI negJ x).ofLp‖ = ‖x.ofLp‖ := by
  simp only [firstFaceFrameChange, LinearIsometryEquiv.trans_apply]
  rw [norm_ofLp_fixedSignedFaceChart, norm_ofLp_signedPairChart_symm]

private theorem secondFaceFrameChange_supNorm (i j : Fin (n + 2)) (negI negJ : Bool)
    (x : EuclideanSpace ℝ (Fin (n + 2))) :
    ‖(secondFaceFrameChange i j negI negJ x).ofLp‖ = ‖x.ofLp‖ := by
  simp only [secondFaceFrameChange, LinearIsometryEquiv.trans_apply]
  rw [norm_ofLp_fixedSignedFaceChart, norm_ofLp_signedPairChart_symm,
    norm_ofLp_positiveFaceSwap]

/-- The first actual face transition preserves its open coordinate cube. -/
theorem signedPairFirstFaceTail_mem_openCube_iff {i j : Fin (n + 2)} (hij : i ≠ j)
    (negI negJ : Bool) {h : ℝ} (hh : 0 < h)
    (y : EuclideanSpace ℝ (Fin (n + 1))) :
    (∀ k, |signedPairFirstFaceTail hij negI negJ y k| < h) ↔ ∀ k, |y k| < h :=
  fixedFaceTail_mem_openCube_iff (firstFaceFrameChange i j negI negJ)
    (by intro x; exact firstFaceFrameChange_first hij negI negJ x)
    (by intro x; exact firstFaceFrameChange_supNorm i j negI negJ x) hh y

/-- The second actual face transition preserves its open coordinate cube. -/
theorem signedPairSecondFaceTail_mem_openCube_iff (i j : Fin (n + 2))
    (negI negJ : Bool) {h : ℝ} (hh : 0 < h)
    (y : EuclideanSpace ℝ (Fin (n + 1))) :
    (∀ k, |signedPairSecondFaceTail i j negI negJ y k| < h) ↔ ∀ k, |y k| < h :=
  fixedFaceTail_mem_openCube_iff (secondFaceFrameChange i j negI negJ)
    (by intro x; exact secondFaceFrameChange_first i j negI negJ x)
    (by intro x; exact secondFaceFrameChange_supNorm i j negI negJ x) hh y

end EuclideanSpace
end

noncomputable section
open Set MeasureTheory
namespace EuclideanSpace

/-- A regular double maximum lies in an actual positive-face seam patch with
strict inner, outer and transverse margins. No cover is supplied as an input. -/
theorem exists_trimmed_cubicalSeamPatch {n : ℕ}
    {h : ℝ} {x : EuclideanSpace ℝ (Fin (n + 2))}
    (hx0 : 0 < x 0) (hxh : x 0 < h) (h01 : x 0 = x 1)
    (hrest : ∀ k : Fin n, |x k.succ.succ| < x 0) :
    ∃ a b s : ℝ, 0 < a ∧ a < b ∧ b < Real.sqrt 2 * h ∧
      0 < s ∧ s < h ∧ ∀ r : ℝ, 0 < r →
        x ∈ (positiveSeamCoordinates n) ⁻¹'
          (Ioo (-r) r ×ˢ ((finSuccEquivProd n) ⁻¹'
            cubicalSeamPatch a b (Real.sqrt 2 * h)
              {w : EuclideanSpace ℝ (Fin n) | ∀ k, |w k| < s})) := by
  have hh : 0 < h := hx0.trans hxh
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  let y := finSuccEquivProd n (positiveSeamCoordinates n x).2
  have hn : (positiveSeamCoordinates n x).1 = 0 := by
    change (x 0 - x 1) / Real.sqrt 2 = 0
    rw [h01, sub_self, zero_div]
  have hy : y.1 = Real.sqrt 2 * x 0 := by
    change (x 0 + x 1) / Real.sqrt 2 = Real.sqrt 2 * x 0
    rw [← h01]
    apply (div_eq_iff hsqrt.ne').mpr
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hy0 : 0 < y.1 := by rw [hy]; positivity
  have hyh : y.1 < Real.sqrt 2 * h := by rw [hy]; exact mul_lt_mul_of_pos_left hxh hsqrt
  let w : EuclideanSpace ℝ (Fin n) := (Real.sqrt 2 * h / y.1) • y.2
  have hw (k : Fin n) : |w k| < h := by
    have hk : y.2 k = x k.succ.succ := rfl
    have hratio : Real.sqrt 2 * h / y.1 = h / x 0 := by
      rw [hy]
      field_simp
    change |(Real.sqrt 2 * h / y.1) * y.2 k| < h
    rw [hratio, hk, abs_mul, abs_of_pos (div_pos hh hx0)]
    calc
      h / x 0 * |x k.succ.succ| < h / x 0 * x 0 :=
        mul_lt_mul_of_pos_left (hrest k) (div_pos hh hx0)
      _ = h := div_mul_cancel₀ h hx0.ne'
  have hnorm : ‖w.ofLp‖ < h := (pi_norm_lt_iff hh).mpr (by
    intro k
    simpa only [Real.norm_eq_abs] using hw k)
  let a := y.1 / 2
  let b := (y.1 + Real.sqrt 2 * h) / 2
  let s := (‖w.ofLp‖ + h) / 2
  have has : 0 < a := by dsimp [a]; positivity
  have hab : a < b := by dsimp [a, b]; nlinarith
  have hbc : b < Real.sqrt 2 * h := by dsimp [b]; linarith
  have hs : 0 < s := by dsimp [s]; linarith [norm_nonneg w.ofLp]
  have hsh : s < h := by dsimp [s]; linarith
  have hws : ‖w.ofLp‖ < s := by dsimp [s]; linarith
  refine ⟨a, b, s, has, hab, hbc, hs, hsh, ?_⟩
  intro r hr
  refine ⟨?_, ?_⟩
  · rw [hn]
    exact ⟨neg_neg_of_pos hr, hr⟩
  · change y ∈ cubicalSeamPatch a b (Real.sqrt 2 * h)
      {w : EuclideanSpace ℝ (Fin n) | ∀ k, |w k| < s}
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · dsimp [a]; linarith
    · dsimp [b]; linarith
    · intro k
      exact (show |w k| ≤ ‖w.ofLp‖ from by
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm w.ofLp k).trans_lt hws

end EuclideanSpace
end

noncomputable section
open Set MeasureTheory
namespace EuclideanSpace

private theorem signedPairChart_tail_lt {n : ℕ} {i j : Fin (n + 2)}
    (hij : i ≠ j) (negI negJ : Bool) (x : EuclideanSpace ℝ (Fin (n + 2)))
    {t : ℝ} (hrest : ∀ k, k ≠ i → k ≠ j → |x k| < t) (k : Fin n) :
    |signedPairChart i j negI negJ x k.succ.succ| < t := by
  rw [signedPairChart_abs_apply]
  apply hrest
  · intro heq
    have hf := congrArg (pairPermutation i j) heq
    rw [Equiv.apply_symm_apply, pairPermutation_first hij] at hf
    have hv := congrArg Fin.val hf
    simp only [Fin.val_succ, Fin.val_zero] at hv
    omega
  · intro heq
    have hf := congrArg (pairPermutation i j) heq
    rw [Equiv.apply_symm_apply, pairPermutation_second] at hf
    have hv := congrArg Fin.val hf
    simp only [Fin.val_succ, Fin.val_one] at hv
    omega

private theorem signed_coordinate_abs (a : ℝ) :
    (if decide (a < 0) then -a else a) = |a| := by
  by_cases ha : a < 0
  · simp only [ha, decide_true, ite_true, abs_of_neg ha]
  · simp only [ha, decide_false, Bool.false_eq_true, ite_false, abs_of_nonneg (le_of_not_gt ha)]

/-- Every regular double maximal coordinate has an actual signed seam frame
and a trimmed patch containing the point at every positive normal radius. -/
theorem exists_signed_trimmed_cubicalSeamPatch {n : ℕ}
    {h : ℝ} {x : EuclideanSpace ℝ (Fin (n + 2))} (hx : x ≠ 0)
    (hxh : ‖x.ofLp‖ < h) {i j : Fin (n + 2)} (hij : i ≠ j)
    (hi : |x i| = ‖x.ofLp‖) (hj : |x j| = ‖x.ofLp‖)
    (hrest : ∀ k, k ≠ i → k ≠ j → |x k| < ‖x.ofLp‖) :
    ∃ negI negJ : Bool, ∃ a b s : ℝ,
      0 < a ∧ a < b ∧ b < Real.sqrt 2 * h ∧ 0 < s ∧ s < h ∧
      ∀ r : ℝ, 0 < r → x ∈ (signedPairChart i j negI negJ) ⁻¹'
        ((positiveSeamCoordinates n) ⁻¹'
          (Ioo (-r) r ×ˢ ((finSuccEquivProd n) ⁻¹'
            cubicalSeamPatch a b (Real.sqrt 2 * h)
              {w : EuclideanSpace ℝ (Fin n) | ∀ k, |w k| < s}))) := by
  have hrho : 0 < ‖x.ofLp‖ := norm_pos_iff.mpr fun hz =>
    hx ((WithLp.ofLp_injective 2) hz)
  let negI := decide (x i < 0)
  let negJ := decide (x j < 0)
  let A := signedPairChart i j negI negJ
  have hfirst : A x 0 = ‖x.ofLp‖ := by
    rw [signedPairChart_apply_zero hij, signed_coordinate_abs, hi]
  have hsecond : A x 1 = ‖x.ofLp‖ := by
    rw [signedPairChart_apply_one, signed_coordinate_abs, hj]
  obtain ⟨a, b, s, ha, hab, hbc, hs, hsh, hpatch⟩ :=
    exists_trimmed_cubicalSeamPatch (x := A x)
      (by rw [hfirst]; exact hrho) (by rw [hfirst]; exact hxh)
      (hfirst.trans hsecond.symm) (by
        intro k
        rw [hfirst]
        exact signedPairChart_tail_lt hij negI negJ x hrest k)
  exact ⟨negI, negJ, a, b, s, ha, hab, hbc, hs, hsh, hpatch⟩

end EuclideanSpace
end

noncomputable section

open Set MeasureTheory
open scoped InnerProductSpace

namespace EuclideanSpace

variable {n : ℕ}

/-- The strict cone over one signed coordinate face of the open cube. -/
def signedFacePyramid (h : ℝ) (f : Fin (n + 2) × Bool) :
    Set (EuclideanSpace ℝ (Fin (n + 2))) :=
  {x | 0 < (if f.2 then -x f.1 else x f.1) ∧
    (if f.2 then -x f.1 else x f.1) < h ∧
    ∀ j, j ≠ f.1 → |x j| < (if f.2 then -x f.1 else x f.1)}

private theorem fixedSignedFaceChart_symm_single (i : Fin (n + 2))
    (negI : Bool) (t : ℝ) :
    (fixedSignedFaceChart i negI).symm (EuclideanSpace.single 0 t) =
      EuclideanSpace.single i (if negI then -t else t) := by
  apply ext_inner_left ℝ
  intro v
  rw [← LinearIsometryEquiv.inner_map_eq_flip,
    EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right,
    fixedSignedFaceChart_apply_zero]
  cases negI <;> simp

private theorem fixedSignedFaceChart_single (i : Fin (n + 2)) (negI : Bool)
    (x : EuclideanSpace ℝ (Fin (n + 2))) :
    fixedSignedFaceChart i negI (EuclideanSpace.single i (x i)) =
      EuclideanSpace.single 0 (fixedSignedFaceChart i negI x 0) := by
  apply (fixedSignedFaceChart i negI).symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply, fixedSignedFaceChart_symm_single,
    fixedSignedFaceChart_apply_zero]
  cases negI <;> simp

private theorem norm_erase_coordinate_lt {m : ℕ} (i : Fin m)
    (x : EuclideanSpace ℝ (Fin m)) {t : ℝ} (ht : 0 < t) :
    ‖(x - EuclideanSpace.single i (x i)).ofLp‖ < t ↔
      ∀ j, j ≠ i → |x j| < t := by
  rw [pi_norm_lt_iff ht]
  constructor
  · intro h j hji
    simpa only [PiLp.sub_apply, PiLp.single_apply, ite_eq_right hji,
      sub_zero, Real.norm_eq_abs] using h j
  · intro h j
    by_cases hji : j = i
    · subst j
      simpa only [PiLp.sub_apply, PiLp.single_apply, ite_true, sub_self, norm_zero] using ht
    · simpa only [PiLp.sub_apply, PiLp.single_apply, ite_eq_right hji,
        sub_zero, Real.norm_eq_abs] using h j hji

private theorem fixedSignedFaceChart_other_coordinates (i : Fin (n + 2))
    (negI : Bool) (x : EuclideanSpace ℝ (Fin (n + 2))) {t : ℝ} (ht : 0 < t) :
    (∀ j, j ≠ 0 → |fixedSignedFaceChart i negI x j| < t) ↔
      ∀ j, j ≠ i → |x j| < t := by
  rw [← norm_erase_coordinate_lt 0 _ ht, ← norm_erase_coordinate_lt i x ht]
  have he := norm_ofLp_fixedSignedFaceChart i negI (x - EuclideanSpace.single i (x i))
  rw [map_sub, fixedSignedFaceChart_single] at he
  rw [he]

/-- The fixed chart identifies the literal strict cone with the standard
face-pyramid domain used by the retained Sobolev witness. -/
theorem preimage_facePyramid_fixedSignedFaceChart {h : ℝ} (hh : 0 < h)
    (f : Fin (n + 2) × Bool) :
    (fixedSignedFaceChart f.1 f.2) ⁻¹'
        ((finSuccEquivProd (n + 1)) ⁻¹'
          facePyramid h {y : EuclideanSpace ℝ (Fin (n + 1)) | ∀ j, |y j| < h}) =
      signedFacePyramid h f := by
  ext x
  rw [facePyramid_openCube hh]
  change (0 < fixedSignedFaceChart f.1 f.2 x 0 ∧
    fixedSignedFaceChart f.1 f.2 x 0 < h ∧
    ∀ j : Fin (n + 1), |fixedSignedFaceChart f.1 f.2 x j.succ| <
      fixedSignedFaceChart f.1 f.2 x 0) ↔ _
  have htail : (∀ j : Fin (n + 1), |fixedSignedFaceChart f.1 f.2 x j.succ| <
      fixedSignedFaceChart f.1 f.2 x 0) ↔
      ∀ j, j ≠ 0 → |fixedSignedFaceChart f.1 f.2 x j| <
        fixedSignedFaceChart f.1 f.2 x 0 := by
    constructor
    · intro hj j
      refine Fin.cases ?_ (fun k => ?_) j
      · simp
      · intro _
        exact hj k
    · intro hj j
      exact hj j.succ (Fin.succ_ne_zero j)
  rw [htail]
  constructor
  · rintro ⟨hx0, hxh, hxj⟩
    have hj := (fixedSignedFaceChart_other_coordinates f.1 f.2 x hx0).mp hxj
    exact ⟨by simpa only [fixedSignedFaceChart_apply_zero] using hx0,
      by simpa only [fixedSignedFaceChart_apply_zero] using hxh,
      by simpa only [fixedSignedFaceChart_apply_zero] using hj⟩
  · rintro ⟨hx0, hxh, hxj⟩
    have h0 : 0 < fixedSignedFaceChart f.1 f.2 x 0 := by
      simpa only [fixedSignedFaceChart_apply_zero] using hx0
    refine ⟨h0, ?_, (fixedSignedFaceChart_other_coordinates f.1 f.2 x h0).mpr ?_⟩
    · simpa only [fixedSignedFaceChart_apply_zero] using hxh
    · simpa only [fixedSignedFaceChart_apply_zero] using hxj

private theorem abs_selected_signed_coordinate {i : Fin (n + 2)} {negI : Bool}
    {x : EuclideanSpace ℝ (Fin (n + 2))}
    (hx : 0 < (if negI then -x i else x i)) :
    |x i| = (if negI then -x i else x i) := by
  cases negI
  · exact abs_of_pos hx
  · exact abs_of_neg (by change 0 < -x i at hx; linarith)

/-- Each strict signed face cone lies in the original open cube. -/
theorem signedFacePyramid_subset_openCube (h : ℝ) (f : Fin (n + 2) × Bool) :
    signedFacePyramid h f ⊆ {x : EuclideanSpace ℝ (Fin (n + 2)) | ∀ j, |x j| < h} := by
  intro x hx j
  by_cases hji : j = f.1
  · subst j
    rw [abs_selected_signed_coordinate hx.1]
    exact hx.2.1
  · exact (hx.2.2 j hji).trans hx.2.1

/-- The strict face cones are open, so all later restriction and indicator
operations use their actual measurable domains. -/
theorem isOpen_signedFacePyramid (h : ℝ) (f : Fin (n + 2) × Bool) :
    IsOpen (signedFacePyramid h f) := by
  let a : EuclideanSpace ℝ (Fin (n + 2)) → ℝ := fun x => if f.2 then -x f.1 else x f.1
  have hcoord : Continuous (fun x : EuclideanSpace ℝ (Fin (n + 2)) => x f.1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) f.1).continuous
  have ha : Continuous a := by
    by_cases hb : f.2 = true
    · simp only [a, ite_eq_left hb]
      exact hcoord.neg
    · simp only [a, ite_eq_right hb]
      exact hcoord
  have hother : IsOpen {x : EuclideanSpace ℝ (Fin (n + 2)) |
      ∀ j, j ≠ f.1 → |x j| < a x} := by
    have he : {x : EuclideanSpace ℝ (Fin (n + 2)) | ∀ j, j ≠ f.1 → |x j| < a x} =
        ⋂ j : Fin (n + 2), {x | j ≠ f.1 → |x j| < a x} := by
      ext x
      simp only [mem_ofPred_eq, mem_iInter]
    rw [he]
    apply isOpen_iInter_of_finite
    intro j
    by_cases hj : j = f.1
    · subst j
      simp
    · have heq : {x : EuclideanSpace ℝ (Fin (n + 2)) | j ≠ f.1 → |x j| < a x} =
          {x | |x j| < a x} := by
        ext x
        change (j ≠ f.1 → |x j| < a x) ↔ |x j| < a x
        exact ⟨fun h => h hj, fun h _ => h⟩
      rw [heq]
      exact isOpen_lt (EuclideanSpace.proj j).continuous.abs ha
  exact (isOpen_lt continuous_const ha).inter
    ((isOpen_lt ha continuous_const).inter hother)

/-- Different strict signed faces have disjoint physical pyramids. -/
theorem pairwise_disjoint_signedFacePyramid (h : ℝ) :
    Pairwise (fun f g => Disjoint (signedFacePyramid (n := n) h f) (signedFacePyramid h g)) := by
  rintro ⟨i, b⟩ ⟨j, c⟩ hij
  apply Set.disjoint_left.mpr
  intro x hxi hxj
  have hai := abs_selected_signed_coordinate hxi.1
  have haj := abs_selected_signed_coordinate hxj.1
  by_cases h : i = j
  · subst j
    cases b <;> cases c
    · exact hij rfl
    · have hp := hxi.1
      have hm := hxj.1
      change 0 < x i at hp
      change 0 < -x i at hm
      linarith
    · have hm := hxi.1
      have hp := hxj.1
      change 0 < -x i at hm
      change 0 < x i at hp
      linarith
    · exact hij rfl
  · have hi := hxi.2.2 j (Ne.symm h)
    have hj := hxj.2.2 i h
    rw [← hai] at hi
    rw [← haj] at hj
    exact (lt_asymm hi hj)

private theorem ae_coordinate_ne_mul {i j : Fin (n + 2)} (hij : i ≠ j) (c : ℝ) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin (n + 2)) ∂volume, x i ≠ c * x j := by
  let L : EuclideanSpace ℝ (Fin (n + 2)) →ₗ[ℝ] ℝ :=
    (EuclideanSpace.proj i).toLinearMap - c • (EuclideanSpace.proj j).toLinearMap
  have hproper : L.ker ≠ ⊤ := by
    intro he
    have hm : EuclideanSpace.single i 1 ∈ L.ker := by rw [he]; trivial
    change (EuclideanSpace.single i 1) i - c * (EuclideanSpace.single i 1) j = 0 at hm
    simp only [PiLp.single_apply, ite_true, ite_eq_right hij.symm,
      mul_zero, sub_zero, one_ne_zero] at hm
  have hz := MeasureTheory.Measure.addHaar_submodule volume L.ker hproper
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with x hx
  intro he
  apply hx
  change x i - c * x j = 0
  exact sub_eq_zero.mpr he

private theorem ae_distinct_coordinate_abs :
    ∀ᵐ x : EuclideanSpace ℝ (Fin (n + 2)) ∂volume,
      ∀ i j, i ≠ j → |x i| ≠ |x j| := by
  apply ae_all_iff.mpr
  intro i
  apply ae_all_iff.mpr
  intro j
  by_cases hij : i = j
  · exact Filter.Eventually.of_forall (fun _ h => (h hij).elim)
  · filter_upwards [ae_coordinate_ne_mul hij 1, ae_coordinate_ne_mul hij (-1)] with x hp hm
    intro _ he
    rcases abs_eq_abs.mp he with he | he
    · exact hp (by simpa only [one_mul] using he)
    · exact hm (by simpa only [neg_one_mul] using he)

/-- Up to the actual null set of coordinate ties, the finite family is a
partition of the whole open cube. This is a measure statement, not removability. -/
theorem iUnion_signedFacePyramid_ae_eq_openCube (h : ℝ) :
    (⋃ f : Fin (n + 2) × Bool, signedFacePyramid h f) =ᵐ[volume]
      {x : EuclideanSpace ℝ (Fin (n + 2)) | ∀ j, |x j| < h} := by
  filter_upwards [ae_distinct_coordinate_abs (n := n)] with x hx
  apply propext
  constructor
  · intro hxU
    rcases mem_iUnion.mp hxU with ⟨f, hf⟩
    exact signedFacePyramid_subset_openCube h f hf
  · intro hxQ
    obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image (fun j : Fin (n + 2) => |x j|)
      Finset.univ_nonempty
    have hmax : ∀ j, |x j| ≤ |x i| := fun j => hi j (Finset.mem_univ j)
    have hpos : 0 < |x i| := by
      by_contra h
      have hz : ∀ j, x j = 0 := by
        intro j
        exact abs_eq_zero.mp (le_antisymm ((hmax j).trans (le_of_not_gt h)) (abs_nonneg _))
      exact hx 0 1 (by norm_num) (by rw [hz 0, hz 1])
    have hstrict : ∀ j, j ≠ i → |x j| < |x i| :=
      fun j hji => lt_of_le_of_ne (hmax j) (hx j i hji)
    by_cases hxi : 0 < x i
    · refine mem_iUnion.mpr ⟨(i, false), ?_⟩
      change 0 < x i ∧ x i < h ∧ ∀ j, j ≠ i → |x j| < x i
      rw [abs_of_pos hxi] at hstrict
      exact ⟨hxi, by simpa only [abs_of_pos hxi] using hxQ i, hstrict⟩
    · have hneg : x i < 0 := lt_of_le_of_ne (le_of_not_gt hxi)
        (fun he => hpos.ne' (by rw [he, abs_zero]))
      refine mem_iUnion.mpr ⟨(i, true), ?_⟩
      change 0 < -x i ∧ -x i < h ∧ ∀ j, j ≠ i → |x j| < -x i
      rw [abs_of_neg hneg] at hstrict
      exact ⟨by linarith, by simpa only [abs_of_neg hneg] using hxQ i, hstrict⟩

/-- On each strict cone, the fixed face datum and the original cube radial map
are literally the same function, before any almost-everywhere replacement. -/
theorem fixedSignedFace_radial_agreement {h : ℝ} (hh : 0 < h)
    (f : Fin (n + 2) × Bool) (Φ : EuclideanSpace ℝ (Fin (n + 2)) → ℝ)
    {x : EuclideanSpace ℝ (Fin (n + 2))} (hx : x ∈ signedFacePyramid h f) :
    Φ ((fixedSignedFaceChart f.1 f.2).symm
      ((finSuccEquivProd (n + 1)).symm
        (h, faceProjection h (fixedSignedFaceChart f.1 f.2 x)))) =
      Φ (cubeRadialProjection h x) := by
  have hpre := hx
  rw [← preimage_facePyramid_fixedSignedFaceChart hh f] at hpre
  unfold fixedSignedFaceChart at hpre ⊢
  exact signed_firstFace_radial_agreement _ _ _ _ hh Φ hpre

end EuclideanSpace
end

/-! Boundary projection and actual signed inward normal slices. -/

noncomputable section

open Set Filter MeasureTheory EuclideanSpace
open scoped ENNReal RealInnerProductSpace Topology

namespace EuclideanSpace

/-- The actual cube radial projection takes every point to the cube boundary.
At zero this uses its fixed boundary-point convention. -/
theorem norm_ofLp_cubeRadialProjection {n : ℕ} {h : ℝ} (hh : 0 < h)
    (x : EuclideanSpace ℝ (Fin (n + 2))) :
    ‖(cubeRadialProjection h x).ofLp‖ = h := by
  by_cases hx : x = 0
  · rw [cubeRadialProjection, ite_eq_left hx]
    change ‖h • (Pi.single (0 : Fin (n + 2)) (1 : ℝ))‖ = h
    rw [norm_smul, Pi.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_of_pos hh]
  · have hn : ‖x.ofLp‖ ≠ 0 := norm_ne_zero_iff.mpr fun hz =>
      hx ((WithLp.ofLp_injective 2) hz)
    simp only [cubeRadialProjection, ite_eq_right hx, WithLp.ofLp_smul, norm_smul,
      Real.norm_eq_abs, abs_div, abs_of_pos hh, abs_of_nonneg (norm_nonneg _)]
    exact div_mul_cancel₀ h hn

/-- Pointwise boundary target values are preserved by the literal radial map.
No closedness or regularity of the target set is needed for this assertion. -/
theorem cubeRadialProjection_preserves_target {n : ℕ} {F : Type*} {h : ℝ}
    (hh : 0 < h) (Φ : EuclideanSpace ℝ (Fin (n + 2)) → F) (K : Set F)
    (hK : ∀ z, ‖z.ofLp‖ = h → Φ z ∈ K) (x : EuclideanSpace ℝ (Fin (n + 2))) :
    Φ (cubeRadialProjection h x) ∈ K :=
  hK _ (norm_ofLp_cubeRadialProjection hh x)

end EuclideanSpace
end

noncomputable section

open Set Filter MeasureTheory EuclideanSpace
open scoped ENNReal RealInnerProductSpace Topology

namespace EuclideanSpace

/-- An actual inward normal slice of a signed face stays in that face pyramid
on every fixed trimmed face, and the SAME radial map is the expected dilation. -/
theorem cubeRadialProjection_signed_normal_slice {n : ℕ} {h δ s : ℝ}
    (hh : 0 < h) (hδh : δ < h) (hs : 0 < s) (hsδ : s < δ)
    (f : Fin (n + 2) × Bool) (y : EuclideanSpace ℝ (Fin (n + 1)))
    (hy : ‖y.ofLp‖ ≤ h - δ) :
    cubeRadialProjection h ((fixedSignedFaceChart f.1 f.2).symm
      ((finSuccEquivProd (n + 1)).symm (h - s, y))) =
      (fixedSignedFaceChart f.1 f.2).symm
        ((finSuccEquivProd (n + 1)).symm (h, (h / (h - s)) • y)) := by
  let A := fixedSignedFaceChart f.1 f.2
  let e := finSuccEquivProd (n + 1)
  let x := A.symm (e.symm (h - s, y))
  have hden : 0 < h - s := sub_pos.mpr (hsδ.trans hδh)
  have hr : 0 < h / (h - s) := div_pos hh hden
  have hscaled : ∀ j, |((h / (h - s)) • y) j| < h := by
    intro j
    have hj : |y j| ≤ h - δ := by
      exact (show |y j| ≤ ‖y.ofLp‖ from by
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm y.ofLp j).trans hy
    change |(h / (h - s)) * y j| < h
    rw [abs_mul, abs_of_pos hr]
    calc
      h / (h - s) * |y j| ≤ h / (h - s) * (h - δ) :=
        mul_le_mul_of_nonneg_left hj hr.le
      _ < h := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
        nlinarith
  have hxS : x ∈ signedFacePyramid h f := by
    rw [← preimage_facePyramid_fixedSignedFaceChart hh f]
    change e (A x) ∈ facePyramid h
      {z : EuclideanSpace ℝ (Fin (n + 1)) | ∀ j, |z j| < h}
    dsimp only [x]
    rw [A.apply_symm_apply, e.apply_symm_apply]
    exact ⟨hden, by linarith, hscaled⟩
  have hpoint : A.symm (e.symm (h, faceProjection h (A x))) =
      cubeRadialProjection h x := by
    ext i
    exact fixedSignedFace_radial_agreement hh f (fun z => z i) hxS
  have hproj : faceProjection h (A x) = (h / (h - s)) • y := by
    dsimp only [x]
    rw [A.apply_symm_apply]
    rfl
  change cubeRadialProjection h x = A.symm (e.symm (h, (h / (h - s)) • y))
  rw [← hpoint, hproj]

end EuclideanSpace
end

noncomputable section

namespace EuclideanSpace

variable {n : ℕ}

/-- The inverse of the actual signed pair chart sends each basis vector to the
corresponding signed original basis vector. No distinctness premise is needed
for this isometry identity. -/
theorem signedPairChart_symm_single (i j : Fin (n + 2)) (negI negJ : Bool)
    (k : Fin (n + 2)) :
    (signedPairChart i j negI negJ).symm (single k 1) =
      let σ := (Equiv.swap i 0).trans (Equiv.swap ((Equiv.swap i 0) j) 1)
      if (if k = 0 then negI else if k = 1 then negJ else false) then
        -single (σ.symm k) 1 else single (σ.symm k) 1 := by
  let σ := (Equiv.swap i 0).trans (Equiv.swap ((Equiv.swap i 0) j) 1)
  let r : Fin (n + 2) → ℝ ≃ₗᵢ[ℝ] ℝ := fun l =>
    if l = 0 then (if negI then LinearIsometryEquiv.neg ℝ else .refl ℝ ℝ)
    else if l = 1 then (if negJ then LinearIsometryEquiv.neg ℝ else .refl ℝ ℝ)
    else .refl ℝ ℝ
  change (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ).symm
      ((LinearIsometryEquiv.piLpCongrRight 2 r).symm (single k 1)) =
    if (if k = 0 then negI else if k = 1 then negJ else false) then
      -single (σ.symm k) 1 else single (σ.symm k) 1
  rw [LinearIsometryEquiv.piLpCongrRight_symm,
    LinearIsometryEquiv.piLpCongrRight_single,
    LinearIsometryEquiv.piLpCongrLeft_symm,
    LinearIsometryEquiv.piLpCongrLeft_single]
  by_cases hk0 : k = 0
  · simp only [r, ite_eq_left hk0]
    cases negI
    · rfl
    · exact PiLp.single_neg _ _
  · simp only [r, ite_eq_right hk0]
    by_cases hk1 : k = 1
    · simp only [ite_eq_left hk1]
      cases negJ
      · rfl
      · exact PiLp.single_neg _ _
    · simp only [ite_eq_right hk1]
      rfl

/-- Translating the inverse signed chart changes its origin but not its actual
signed linear part. The formula uses the same existing chart as the face API. -/
theorem translated_signedPairChart_symm_single
    (i j : Fin (n + 2)) (negI negJ : Bool)
    (b : EuclideanSpace ℝ (Fin (n + 2))) (k : Fin (n + 2)) :
    let e := (signedPairChart i j negI negJ).symm.toAffineIsometryEquiv.trans
      (AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin (n + 2))) b)
    let σ := (Equiv.swap i 0).trans (Equiv.swap ((Equiv.swap i 0) j) 1)
    e.linearIsometryEquiv (single k 1) =
      if (if k = 0 then negI else if k = 1 then negJ else false) then
        -single (σ.symm k) 1 else single (σ.symm k) 1 := by
  change (signedPairChart i j negI negJ).symm (single k 1) = _
  exact signedPairChart_symm_single i j negI negJ k

end EuclideanSpace
end

noncomputable section

namespace EuclideanSpace

variable {n : ℕ}

/-- The first signed face level of a mesh cell equals a signed original
coordinate lattice level. The upper vertex is used for a positive face and
the lower vertex for a negative face. -/
theorem signedPairChart_grid_face_level_zero
    {i j : Fin (n + 2)} (hij : i ≠ j) (negI negJ : Bool)
    (a : Fin (n + 2) → ℝ) (ℓ : ℝ) (z : Fin (n + 2) → ℤ) :
    let c : EuclideanSpace ℝ (Fin (n + 2)) :=
      WithLp.toLp 2 (fun k => a k + ℓ * ((z k : ℝ) + 1 / 2))
    signedPairChart i j negI negJ c 0 + ℓ / 2 =
      if negI then -(a i + ℓ * (z i : ℝ))
      else a i + ℓ * ((z i + 1 : ℤ) : ℝ) := by
  dsimp only
  rw [signedPairChart_apply_zero hij]
  cases negI
  · change a i + ℓ * ((z i : ℝ) + 1 / 2) + ℓ / 2 =
      a i + ℓ * ((z i + 1 : ℤ) : ℝ)
    rw [Int.cast_add, Int.cast_one]
    ring
  · change -(a i + ℓ * ((z i : ℝ) + 1 / 2)) + ℓ / 2 =
      -(a i + ℓ * (z i : ℝ))
    ring

/-- The second signed face level of the same mesh cell uses the corresponding
original coordinate lattice level, with no dependence of the good sets on the cell. -/
theorem signedPairChart_grid_face_level_one
    (i j : Fin (n + 2)) (negI negJ : Bool)
    (a : Fin (n + 2) → ℝ) (ℓ : ℝ) (z : Fin (n + 2) → ℤ) :
    let c : EuclideanSpace ℝ (Fin (n + 2)) :=
      WithLp.toLp 2 (fun k => a k + ℓ * ((z k : ℝ) + 1 / 2))
    signedPairChart i j negI negJ c 1 + ℓ / 2 =
      if negJ then -(a j + ℓ * (z j : ℝ))
      else a j + ℓ * ((z j + 1 : ℤ) : ℝ) := by
  dsimp only
  rw [signedPairChart_apply_one]
  cases negJ
  · change a j + ℓ * ((z j : ℝ) + 1 / 2) + ℓ / 2 =
      a j + ℓ * ((z j + 1 : ℤ) : ℝ)
    rw [Int.cast_add, Int.cast_one]
    ring
  · change -(a j + ℓ * ((z j : ℝ) + 1 / 2)) + ℓ / 2 =
      -(a j + ℓ * (z j : ℝ))
    ring

end EuclideanSpace
end


noncomputable section
open Set MeasureTheory

namespace EuclideanSpace

/-- The actual signed face chart pulls the physical open transverse cube
back to the original open parameter cube, with no coordinate-normal sign loss. -/
theorem preimage_transverseCube_fixedSignedFaceChart {n : ℕ}
    (i : Fin (n + 2)) (neg : Bool) (c : EuclideanSpace ℝ (Fin (n + 2)))
    {h : ℝ} (hh : 0 < h) :
    (fun y : EuclideanSpace ℝ (Fin (n + 1)) =>
      c + (fixedSignedFaceChart i neg).symm ((finSuccEquivProd (n + 1)).symm (h, y))) ⁻¹'
        {x | ∀ j, j ≠ i → |x j - c j| < h} = {y | ∀ k, |y k| < h} := by
  ext y
  let x := (fixedSignedFaceChart i neg).symm ((finSuccEquivProd (n + 1)).symm (h, y))
  change (∀ j, j ≠ i → |(c + x) j - c j| < h) ↔ ∀ k, |y k| < h
  simp only [PiLp.add_apply, add_sub_cancel_left]
  rw [← fixedSignedFaceChart_other_coordinates i neg x hh]
  have hx : fixedSignedFaceChart i neg x = (finSuccEquivProd (n + 1)).symm (h, y) :=
    (fixedSignedFaceChart i neg).apply_symm_apply _
  rw [hx]
  constructor
  · intro hy k
    exact hy k.succ (Fin.succ_ne_zero k)
  · intro hy j
    refine Fin.cases ?_ (fun k => ?_) j
    · simp
    · intro _
      exact hy k

end EuclideanSpace
end
