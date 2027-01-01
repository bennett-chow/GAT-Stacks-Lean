import Continuation.DeterminantThom.Calibration.SmoothSimplex
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

/-! Original model-simplex and calibrated determinant-class producer. -/


noncomputable section
open Set Function TopologicalSpace
open scoped Topology Manifold ContDiff
namespace IndexTheory.DeRham

/-- The affine map `x ↦ (n + 1) x - 𝟙`; on the standard simplex its image is the simplex with
barycentre `0` and vertices `-𝟙, -𝟙 + (n + 1) eᵢ`. -/
def tauMap (n : ℕ) (x : Fin n → ℝ) : Fin n → ℝ :=
  ((n : ℝ) + 1) • x - fun _ => 1

theorem contDiff_tauMap (n : ℕ) : ContDiff ℝ ∞ (tauMap n) :=
  (contDiff_id.const_smul _).sub contDiff_const


/-- The smooth singular `n`-simplex `τ` of `ℝ^n` around the origin. -/
def tauSimplex (n : ℕ) : SmoothSimplex 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ) n :=
  SmoothSimplex.ofContMDiff (tauMap n) (contDiff_tauMap n).contMDiff


theorem tauMap_faceMap_far (m : ℕ) (i : Fin (m + 2)) (x : Fin m → ℝ) :
    ∃ j, 1 / ((m : ℝ) + 1) ≤ |tauMap (m + 1) (faceMap i x) j| := by
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · by_contra h
    push Not at h
    have hsum : ∑ j, tauMap (m + 1) (faceMap 0 x) j = 1 := by
      simp only [tauMap, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one]
      rw [faceMap_zero, slantCoord, Fin.sum_insertNth, sub_add_cancel]
      push_cast
      ring
    have hlt : ∑ j, tauMap (m + 1) (faceMap 0 x) j < ∑ _j : Fin (m + 1), 1 / ((m : ℝ) + 1) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        (fun j _ => lt_of_le_of_lt (le_abs_self _) (h j))
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    push_cast at hlt
    rw [mul_one_div_cancel hm.ne'] at hlt
    exact lt_irrefl _ hlt
  · refine ⟨j, ?_⟩
    rw [faceMap_succ, zeroCoord]
    simp only [tauMap, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.insertNth_apply_same,
      mul_zero, zero_sub, abs_neg, abs_one]
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

theorem tauMap_faceMap_norm (m : ℕ) (i : Fin (m + 2)) (x : Fin m → ℝ) :
    1 / ((m : ℝ) + 1) ≤ ‖tauMap (m + 1) (faceMap i x)‖ := by
  obtain ⟨j, hj⟩ := tauMap_faceMap_far m i x
  refine hj.trans ?_
  rw [← Real.norm_eq_abs]
  exact norm_le_pi_norm _ j

theorem tauSimplex_face_apply (m : ℕ) (i : Fin (m + 2)) (x : stdSimplexAff m) :
    ((tauSimplex (m + 1)).face i).1 x = tauMap (m + 1) (faceMap i x) :=
  rfl


end IndexTheory.DeRham
