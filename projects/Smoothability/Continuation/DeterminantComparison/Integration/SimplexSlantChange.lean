import Continuation.DeterminantComparison.Integration.StandardSimplexIntegrals
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.LinearAlgebra.Matrix.Block

/-! # Changing the parametrisation of the slanted face

The slanted face `∑ xᵢ = 1` of the standard simplex in `ℝ^{k+1}` is parametrised by
`slantCoord j` for every `j`, by solving for the coordinate `x_j`. All these parametrisations
give the same integral over the standard simplex `Δ^k`
(`integral_slantCoord_eq_slantCoord_zero`).

For `j = j' + 1` the change of parameters is `P ∘ S`, where the shear
`S y = (1 - ∑ y, y₁, …, y_k)` has determinant `-1` and the coordinate permutation
`P z = insertNth j' (z 0) (tail z)` moves the first coordinate to position `j'`. Both
preserve Lebesgue measure and map the standard simplex onto itself.
-/

noncomputable section
open MeasureTheory

namespace IndexTheory.DeRham

/-- A volume-preserving measurable equivalence of `ℝ^k` that maps the standard simplex onto
itself does not change integrals over the standard simplex. -/
theorem setIntegral_stdSimplexAff_comp {k : ℕ} (e : (Fin k → ℝ) ≃ᵐ (Fin k → ℝ))
    (he : MeasurePreserving e volume volume) (hΔ : e ⁻¹' stdSimplexAff k = stdSimplexAff k)
    (G : (Fin k → ℝ) → ℝ) :
    ∫ y in stdSimplexAff k, G (e y) = ∫ y in stdSimplexAff k, G y := by
  have h := he.setIntegral_preimage_emb e.measurableEmbedding G (stdSimplexAff k)
  rwa [hΔ] at h

/-! ### The shear `y ↦ (1 - ∑ y, y₁, …, y_k)` -/

/-- The shear of `ℝ^{k+1}` replacing the first coordinate `y₀` by `1 - ∑ y`. -/
def slantShear {k : ℕ} (y : Fin (k + 1) → ℝ) : Fin (k + 1) → ℝ :=
  Fin.cons (1 - ∑ m, y m) (Fin.tail y)

theorem slantShear_zero {k : ℕ} (y : Fin (k + 1) → ℝ) : slantShear y 0 = 1 - ∑ m, y m := by
  simp [slantShear]

theorem slantShear_succ {k : ℕ} (y : Fin (k + 1) → ℝ) (i : Fin k) :
    slantShear y i.succ = y i.succ := by
  simp [slantShear, Fin.tail]

theorem tail_slantShear {k : ℕ} (y : Fin (k + 1) → ℝ) : Fin.tail (slantShear y) = Fin.tail y := by
  simp [slantShear]

theorem sum_slantShear {k : ℕ} (y : Fin (k + 1) → ℝ) : ∑ m, slantShear y m = 1 - y 0 := by
  rw [Fin.sum_univ_succ, slantShear_zero]
  simp only [slantShear_succ]
  rw [Fin.sum_univ_succ (f := y)]
  ring

theorem slantShear_slantShear {k : ℕ} (y : Fin (k + 1) → ℝ) : slantShear (slantShear y) = y := by
  ext i
  cases i using Fin.cases with
  | zero => rw [slantShear_zero, sum_slantShear, sub_sub_cancel]
  | succ i => rw [slantShear_succ, slantShear_succ]

theorem slantShear_mem_stdSimplexAff_iff {k : ℕ} (y : Fin (k + 1) → ℝ) :
    slantShear y ∈ stdSimplexAff (k + 1) ↔ y ∈ stdSimplexAff (k + 1) := by
  simp only [stdSimplexAff, Set.mem_ofPred_eq, sum_slantShear, Fin.forall_fin_succ,
    slantShear_zero, slantShear_succ]
  constructor
  · rintro ⟨⟨h0, hs⟩, h1⟩
    exact ⟨⟨by linarith, hs⟩, by linarith⟩
  · rintro ⟨⟨h0, hs⟩, h1⟩
    exact ⟨⟨by linarith, hs⟩, by linarith⟩

/-- The matrix of the linear part of `slantShear`: first row `-1`, then rows of the identity. -/
private def shearMatrix (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun i j => if i = 0 then -1 else if i = j then 1 else 0

private theorem shearMatrix_det (k : ℕ) : (shearMatrix k).det = -1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · rw [Fin.prod_univ_succ]
    simp [shearMatrix, Fin.succ_ne_zero]
  · intro i j hij
    have hij' : j < i := hij
    have hi : i ≠ 0 := by
      rintro rfl
      exact Fin.not_lt_zero j hij'
    have hji : i ≠ j := by
      rintro rfl
      exact lt_irrefl _ hij'
    simp [shearMatrix, hi, hji]

private theorem slantShear_eq_add_mulVec {k : ℕ} (y : Fin (k + 1) → ℝ) :
    slantShear y = Pi.single 0 1 + Matrix.toLin' (shearMatrix k) y := by
  ext i
  cases i using Fin.cases with
  | zero =>
    rw [slantShear_zero]
    simp [shearMatrix, Matrix.mulVec, dotProduct]
    ring
  | succ i =>
    rw [slantShear_succ]
    simp [shearMatrix, Matrix.mulVec, dotProduct, Fin.succ_ne_zero]

theorem measurePreserving_slantShear (k : ℕ) :
    MeasurePreserving (slantShear (k := k)) volume volume := by
  have hdet : (shearMatrix k).det ≠ 0 := by
    rw [shearMatrix_det]
    norm_num
  have hlin : MeasurePreserving (Matrix.toLin' (shearMatrix k)) volume volume :=
    ⟨(LinearMap.continuous_on_pi _).measurable, by
      rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hdet, shearMatrix_det]
      simp⟩
  have h := (measurePreserving_add_left volume (Pi.single 0 1 : Fin (k + 1) → ℝ)).comp hlin
  have hfun : slantShear (k := k) =
      (fun x => Pi.single 0 1 + x) ∘ Matrix.toLin' (shearMatrix k) := by
    funext y
    exact slantShear_eq_add_mulVec y
  rw [hfun]
  exact h

/-- `slantShear` as a measurable equivalence (it is an involution). -/
def slantShearEquiv (k : ℕ) : (Fin (k + 1) → ℝ) ≃ᵐ (Fin (k + 1) → ℝ) where
  toFun := slantShear
  invFun := slantShear
  left_inv := slantShear_slantShear
  right_inv := slantShear_slantShear
  measurable_toFun := (measurePreserving_slantShear k).measurable
  measurable_invFun := (measurePreserving_slantShear k).measurable

theorem slantShearEquiv_apply {k : ℕ} (y : Fin (k + 1) → ℝ) :
    slantShearEquiv k y = slantShear y := rfl

theorem measurePreserving_slantShearEquiv (k : ℕ) :
    MeasurePreserving (slantShearEquiv k) volume volume :=
  measurePreserving_slantShear k

theorem preimage_slantShearEquiv_stdSimplexAff (k : ℕ) :
    slantShearEquiv k ⁻¹' stdSimplexAff (k + 1) = stdSimplexAff (k + 1) := by
  ext y
  exact slantShear_mem_stdSimplexAff_iff y

/-! ### Moving the first coordinate to position `j` -/

/-- The coordinate permutation `z ↦ insertNth j (z 0) (tail z)` of `ℝ^{k+1}`. -/
def insertTailEquiv {k : ℕ} (j : Fin (k + 1)) : (Fin (k + 1) → ℝ) ≃ᵐ (Fin (k + 1) → ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) j).symm

theorem insertTailEquiv_apply {k : ℕ} (j : Fin (k + 1)) (z : Fin (k + 1) → ℝ) :
    insertTailEquiv j z = Fin.insertNth j (z 0) (Fin.tail z) := by
  simp [insertTailEquiv]

theorem measurePreserving_insertTailEquiv {k : ℕ} (j : Fin (k + 1)) :
    MeasurePreserving (insertTailEquiv j) volume volume :=
  ((volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) j).symm _).comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0)

theorem preimage_insertTailEquiv_stdSimplexAff {k : ℕ} (j : Fin (k + 1)) :
    insertTailEquiv j ⁻¹' stdSimplexAff (k + 1) = stdSimplexAff (k + 1) := by
  ext z
  have h1 : (∀ i, 0 ≤ (Fin.insertNth j (z 0) (Fin.tail z) : Fin (k + 1) → ℝ) i) ↔
      ∀ i, 0 ≤ z i := by
    rw [Fin.forall_iff_succAbove j, Fin.forall_fin_succ (P := fun i => 0 ≤ z i)]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Fin.tail]
  have h2 : ∑ i, (Fin.insertNth j (z 0) (Fin.tail z) : Fin (k + 1) → ℝ) i = ∑ i, z i := by
    rw [Fin.sum_insertNth, Fin.sum_univ_succ (f := z)]
    rfl
  simp only [Set.mem_preimage, insertTailEquiv_apply, stdSimplexAff, Set.mem_ofPred_eq, h1, h2]

/-! ### The change of variables -/

theorem slantCoord_succ_eq {k : ℕ} (j : Fin (k + 1)) (y : Fin (k + 1) → ℝ) :
    slantCoord j.succ y = slantCoord 0 (insertTailEquiv j (slantShearEquiv k y)) := by
  rw [insertTailEquiv_apply, slantShearEquiv_apply, slantShear_zero, tail_slantShear]
  have hsum : ∑ m, (Fin.insertNth j (1 - ∑ m, y m) (Fin.tail y) : Fin (k + 1) → ℝ) m =
      1 - y 0 := by
    rw [Fin.sum_insertNth, Fin.sum_univ_succ (f := y)]
    simp only [Fin.tail]
    ring
  unfold slantCoord
  rw [hsum, Fin.insertNth_zero', sub_sub_cancel, ← Fin.insertNth_succ_cons, Fin.cons_self_tail]

theorem integral_slantCoord_succ {k : ℕ} (j : Fin (k + 1)) (g : (Fin (k + 1 + 1) → ℝ) → ℝ) :
    ∫ y in stdSimplexAff (k + 1), g (slantCoord j.succ y) =
      ∫ y in stdSimplexAff (k + 1), g (slantCoord 0 y) := by
  calc ∫ y in stdSimplexAff (k + 1), g (slantCoord j.succ y)
      = ∫ y in stdSimplexAff (k + 1),
          g (slantCoord 0 (insertTailEquiv j (slantShearEquiv k y))) := by
        simp only [slantCoord_succ_eq]
    _ = ∫ y in stdSimplexAff (k + 1), g (slantCoord 0 (insertTailEquiv j y)) :=
        setIntegral_stdSimplexAff_comp (slantShearEquiv k) (measurePreserving_slantShearEquiv k)
          (preimage_slantShearEquiv_stdSimplexAff k)
          (fun z => g (slantCoord 0 (insertTailEquiv j z)))
    _ = ∫ y in stdSimplexAff (k + 1), g (slantCoord 0 y) :=
        setIntegral_stdSimplexAff_comp (insertTailEquiv j) (measurePreserving_insertTailEquiv j)
          (preimage_insertTailEquiv_stdSimplexAff j) (fun z => g (slantCoord 0 z))

/-- All parametrisations `slantCoord j` of the slanted face give the same integral over the
standard simplex. -/
theorem integral_slantCoord_eq_slantCoord_zero {k : ℕ} (j : Fin (k + 1))
    (g : (Fin (k + 1) → ℝ) → ℝ) :
    ∫ y in stdSimplexAff k, g (slantCoord j y) = ∫ y in stdSimplexAff k, g (slantCoord 0 y) := by
  cases j using Fin.cases with
  | zero => rfl
  | succ j =>
    rcases k with _ | k
    · exact j.elim0
    · exact integral_slantCoord_succ j g

end IndexTheory.DeRham
