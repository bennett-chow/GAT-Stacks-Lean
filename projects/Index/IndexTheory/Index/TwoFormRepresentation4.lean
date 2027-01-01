import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The exterior-square representation in an oriented four-frame

All matrices use the increasing orthonormal bivectors `01,02,03,12,13,23`.
The action is characterized on decomposable bivectors, so the six-dimensional
matrices below are an exterior representation, rather than unrelated matrices.
The geometric identification with the two-form bundle is a separate adapter.
-/

namespace IndexTheory.Index.TwoFormRepresentation4

noncomputable section
open scoped BigOperators Matrix
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- First index in the order `01,02,03,12,13,23`. -/
def pairFirst : Fin 6 → Fin 4 := ![0, 0, 0, 1, 1, 2]

/-- Second index in the order `01,02,03,12,13,23`. -/
def pairSecond : Fin 6 → Fin 4 := ![1, 2, 3, 2, 3, 3]

/-- Coordinates of a decomposable bivector. -/
def wedgeCoordinates (u v : Fin 4 → ℝ) : Fin 6 → ℝ :=
  fun p => u (pairFirst p) * v (pairSecond p) -
    u (pairSecond p) * v (pairFirst p)

/-- The infinitesimal exterior-square action of an arbitrary linear map. -/
def action (A : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  ![![A 0 0 + A 1 1, A 1 2, A 1 3, -A 0 2, -A 0 3, 0],
    ![A 2 1, A 0 0 + A 2 2, A 2 3, A 0 1, 0, -A 0 3],
    ![A 3 1, A 3 2, A 0 0 + A 3 3, 0, A 0 1, A 0 2],
    ![-A 2 0, A 1 0, 0, A 1 1 + A 2 2, A 2 3, -A 1 3],
    ![-A 3 0, 0, A 1 0, A 3 2, A 1 1 + A 3 3, A 1 2],
    ![0, -A 3 0, A 2 0, -A 3 1, A 2 1, A 2 2 + A 3 3]]

/-- The defining exterior-representation rule, on actual decomposable coordinates. -/
theorem action_wedgeCoordinates (A : Matrix (Fin 4) (Fin 4) ℝ)
    (u v : Fin 4 → ℝ) :
    (action A).mulVec (wedgeCoordinates u v) =
      wedgeCoordinates (A.mulVec u) v + wedgeCoordinates u (A.mulVec v) := by
  ext p
  fin_cases p <;>
    simp [action, wedgeCoordinates, pairFirst, pairSecond, Matrix.mulVec,
      dotProduct, Fin.sum_univ_succ] <;> ring

/-- The six decomposable coordinate bivectors are the coordinate basis. -/
theorem wedgeCoordinates_basis (p : Fin 6) :
    wedgeCoordinates (Pi.single (pairFirst p) 1) (Pi.single (pairSecond p) 1) =
      Pi.single p 1 := by
  ext q
  fin_cases p <;> fin_cases q <;>
    norm_num [wedgeCoordinates, pairFirst, pairSecond, Pi.single_apply]

/-- An endomorphism of bivectors is determined by decomposable bivectors. -/
theorem ext_on_wedgeCoordinates {A B : Matrix (Fin 6) (Fin 6) ℝ}
    (h : ∀ u v, A.mulVec (wedgeCoordinates u v) =
      B.mulVec (wedgeCoordinates u v)) : A = B := by
  apply Matrix.ext_of_mulVec_single
  intro p
  simpa only [wedgeCoordinates_basis] using
    h (Pi.single (pairFirst p) 1) (Pi.single (pairSecond p) 1)

/-- The exterior-square matrix of a change of frame. -/
def exteriorSquare (g : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  fun p q => g (pairFirst p) (pairFirst q) * g (pairSecond p) (pairSecond q) -
    g (pairFirst p) (pairSecond q) * g (pairSecond p) (pairFirst q)

/-- Exterior-square frame change on decomposable bivectors. -/
theorem exteriorSquare_wedgeCoordinates (g : Matrix (Fin 4) (Fin 4) ℝ)
    (u v : Fin 4 → ℝ) :
    (exteriorSquare g).mulVec (wedgeCoordinates u v) =
      wedgeCoordinates (g.mulVec u) (g.mulVec v) := by
  ext p
  fin_cases p <;>
    simp [exteriorSquare, wedgeCoordinates, pairFirst, pairSecond, Matrix.mulVec,
      dotProduct, Fin.sum_univ_succ] <;> ring

/-- These frame-change matrices compose as the actual exterior functor. -/
theorem exteriorSquare_mul (g h : Matrix (Fin 4) (Fin 4) ℝ) :
    exteriorSquare (g * h) = exteriorSquare g * exteriorSquare h := by
  apply ext_on_wedgeCoordinates
  intro u v
  simp only [← Matrix.mulVec_mulVec, exteriorSquare_wedgeCoordinates]

theorem exteriorSquare_one : exteriorSquare (1 : Matrix (Fin 4) (Fin 4) ℝ) = 1 := by
  apply ext_on_wedgeCoordinates
  intro u v
  simp only [exteriorSquare_wedgeCoordinates, Matrix.one_mulVec]

theorem exteriorSquare_transpose (g : Matrix (Fin 4) (Fin 4) ℝ) :
    exteriorSquare gᵀ = (exteriorSquare g)ᵀ := by
  ext p q
  simp only [exteriorSquare, Matrix.transpose_apply]
  ring

/-- Exterior-square action respects orthogonal changes of frame. -/
theorem exteriorSquare_orthogonal (g : Matrix (Fin 4) (Fin 4) ℝ)
    (hg : gᵀ * g = 1) : (exteriorSquare g)ᵀ * exteriorSquare g = 1 := by
  rw [← exteriorSquare_transpose, ← exteriorSquare_mul, hg, exteriorSquare_one]

/-- The infinitesimal and group representations intertwine under frame change. -/
theorem action_intertwines (A B g : Matrix (Fin 4) (Fin 4) ℝ)
    (h : A * g = g * B) :
    action A * exteriorSquare g = exteriorSquare g * action B := by
  apply ext_on_wedgeCoordinates
  intro u v
  simp only [← Matrix.mulVec_mulVec, exteriorSquare_wedgeCoordinates,
    action_wedgeCoordinates, Matrix.mulVec_add]
  simp only [Matrix.mulVec_mulVec, h]

/-- The skew matrix having the six supplied upper triangular entries. -/
def skewMatrix (v : Fin 6 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![0, v 0, v 1, v 2], ![-v 0, 0, v 3, v 4],
    ![-v 1, -v 3, 0, v 5], ![-v 2, -v 4, -v 5, 0]]

/-- Every skew matrix is recovered from the six increasing-pair entries. -/
theorem skewMatrix_entries (A : Matrix (Fin 4) (Fin 4) ℝ)
    (hA : ∀ i j, A j i = -A i j) :
    skewMatrix (fun p => A (pairFirst p) (pairSecond p)) = A := by
  have hd (i : Fin 4) : A i i = 0 := by linarith [hA i i]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [skewMatrix, pairFirst, pairSecond, hd]
  all_goals exact (hA _ _).symm

theorem skewMatrix_transpose (v : Fin 6 → ℝ) :
    (skewMatrix v)ᵀ = -skewMatrix v := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply]
  fin_cases i <;> fin_cases j <;> simp [skewMatrix]

/-- The induced action on covectors is the exterior action of the negative
transpose. For a metric connection it coincides with the bivector action. -/
def covectorAction (A : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  action (-Aᵀ)

theorem covectorAction_skewMatrix (v : Fin 6 → ℝ) :
    covectorAction (skewMatrix v) = action (skewMatrix v) := by
  rw [covectorAction, skewMatrix_transpose, neg_neg]

/-- Hodge star for the chosen orientation and the exterior metric. -/
def star : Matrix (Fin 6) (Fin 6) ℝ :=
  ![![0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, -1, 0],
    ![0, 0, 0, 1, 0, 0], ![0, 0, 1, 0, 0, 0],
    ![0, -1, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0]]

/-- Oriented coefficient of the wedge of two two-forms in these coordinates. -/
def wedgeTop (v w : Fin 6 → ℝ) : ℝ :=
  v 0 * w 5 - v 1 * w 4 + v 2 * w 3 +
    v 3 * w 2 - v 4 * w 1 + v 5 * w 0

/-- The star matrix realizes the exterior pairing in this orthonormal basis. -/
theorem dotProduct_star (v w : Fin 6 → ℝ) :
    dotProduct v (star.mulVec w) = wedgeTop v w := by
  simp [star, wedgeTop, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

theorem star_squared : star * star = 1 := by
  ext i j
  simp only [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [star, Matrix.mul_apply, Fin.sum_univ_succ]

theorem trace_star : Matrix.trace star = 0 := by
  norm_num [Matrix.trace, Matrix.diag, star, Fin.sum_univ_succ]

/-- The induced metric connection preserves star infinitesimally. -/
theorem action_skew_commutes_star (v : Fin 6 → ℝ) :
    action (skewMatrix v) * star = star * action (skewMatrix v) := by
  ext i j
  simp only [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [action, skewMatrix, star, Fin.sum_univ_succ]

/-- The exterior-square pairing transforms by the determinant, as required by
its interpretation as an oriented top-form coefficient. -/
theorem exteriorSquare_star_pairing (g : Matrix (Fin 4) (Fin 4) ℝ) :
    (exteriorSquare g)ᵀ * star * exteriorSquare g = g.det • star := by
  rw [Matrix.det_succ_row_zero]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    norm_num [exteriorSquare, pairFirst, pairSecond, star, Fin.sum_univ_succ,
      Fin.succAbove] <;> ring

/-- Positive orthogonal frame changes preserve the two star eigenspaces.
No spin representation or spin assumption appears in this identity. -/
theorem exteriorSquare_commutes_star (g : Matrix (Fin 4) (Fin 4) ℝ)
    (hg : gᵀ * g = 1) (hdet : g.det = 1) :
    exteriorSquare g * star = star * exteriorSquare g := by
  have hp := exteriorSquare_star_pairing g
  rw [hdet, one_smul] at hp
  have ho : exteriorSquare g * (exteriorSquare g)ᵀ = 1 :=
    mul_eq_one_comm.mp (exteriorSquare_orthogonal g hg)
  calc
    exteriorSquare g * star =
        exteriorSquare g * ((exteriorSquare g)ᵀ * star * exteriorSquare g) :=
      congrArg (exteriorSquare g * ·) hp.symm
    _ = star * exteriorSquare g := by simp only [← mul_assoc, ho, one_mul]

/-- The inserted finite trace is invariant under positive orthogonal frame
change; the endomorphism is transformed in the induced two-form basis. -/
theorem trace_star_conjugate (g : Matrix (Fin 4) (Fin 4) ℝ)
    (hg : gᵀ * g = 1) (hdet : g.det = 1)
    (A : Matrix (Fin 6) (Fin 6) ℝ) :
    Matrix.trace (star * ((exteriorSquare g)ᵀ * A * exteriorSquare g)) =
      Matrix.trace (star * A) := by
  have ho : exteriorSquare g * (exteriorSquare g)ᵀ = 1 :=
    mul_eq_one_comm.mp (exteriorSquare_orthogonal g hg)
  simp only [← mul_assoc]
  rw [Matrix.trace_mul_cycle (star * (exteriorSquare g)ᵀ) A (exteriorSquare g)]
  simp only [← mul_assoc]
  rw [exteriorSquare_commutes_star g hg hdet,
    mul_assoc star (exteriorSquare g) (exteriorSquare g)ᵀ, ho, mul_one]

/-- The quadratic inserted trace in the signature coefficient also descends
under the same frame change. -/
theorem trace_star_conjugate_squared (g : Matrix (Fin 4) (Fin 4) ℝ)
    (hg : gᵀ * g = 1) (hdet : g.det = 1)
    (A : Matrix (Fin 6) (Fin 6) ℝ) :
    Matrix.trace (star * ((exteriorSquare g)ᵀ * A * exteriorSquare g) *
      ((exteriorSquare g)ᵀ * A * exteriorSquare g)) =
      Matrix.trace (star * A * A) := by
  have ho : exteriorSquare g * (exteriorSquare g)ᵀ = 1 :=
    mul_eq_one_comm.mp (exteriorSquare_orthogonal g hg)
  have he : ((exteriorSquare g)ᵀ * A * exteriorSquare g) *
      ((exteriorSquare g)ᵀ * A * exteriorSquare g) =
      (exteriorSquare g)ᵀ * (A * A) * exteriorSquare g := by
    simp only [mul_assoc]
    rw [← mul_assoc (exteriorSquare g) (exteriorSquare g)ᵀ (A * exteriorSquare g),
      ho, one_mul]
  rw [mul_assoc, he, trace_star_conjugate g hg hdet, ← mul_assoc]

/-- The polarized trace identity of the genuine exterior-square action. -/
theorem trace_star_action_mul (v w : Fin 6 → ℝ) :
    Matrix.trace (star * action (skewMatrix v) * action (skewMatrix w)) =
      -4 * wedgeTop v w := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  simp [action, skewMatrix, star, wedgeTop,
    Fin.sum_univ_succ]
  ring

end
end IndexTheory.Index.TwoFormRepresentation4
