import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.ShellMarks.ScaledJets
import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.MarkedCollars.JointCut

/-! Normalize either side of an actual marked radial collar to the shared retained plateau. -/
noncomputable section
open Set Filter Metric Manifold Function
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold

/-- A compact body is kept on the inner side of its outer collar and on the outer
side of each excised child collar. -/
inductive BodyCutSide
  | keepInside
  | keepOutside
  deriving DecidableEq

def BodyCutSide.plateau : BodyCutSide → ℝ
  | .keepInside => 5 / 4
  | .keepOutside => 7 / 4

def bodyFaceCut (s : BodyCutSide) (t u : ℝ) : ℝ := (t-s.plateau)⁻¹ * (u-t)

theorem face_plateau (s : BodyCutSide) {t : ℝ} (ht : t ∈ Icc (23 / 16 : ℝ) (25 / 16)) :
    bodyFaceCut s t s.plateau = -1 := by
  have hn : t - s.plateau ≠ 0 := by
    cases s <;> unfold BodyCutSide.plateau <;> linarith [ht.1,ht.2]
  rw [bodyFaceCut,← neg_sub t s.plateau,mul_neg,inv_mul_cancel₀ hn]

theorem BodyCutSide.gap {t : ℝ} (s : BodyCutSide) (ht : t ∈ Icc (23 / 16 : ℝ) (25 / 16)) :
    (3 / 16 : ℝ) ≤ |t - s.plateau| ∧ |t - s.plateau| ≤ 5 / 16 := by
  cases s with
  | keepInside => simp only [plateau,abs_of_nonneg (show 0 ≤ t-5/4 by linarith [ht.1])]
                  constructor <;> linarith [ht.1,ht.2]
  | keepOutside => simp only [plateau,abs_of_nonpos (show t-7/4 ≤ 0 by linarith [ht.2])]
                   constructor <;> linarith [ht.1,ht.2]

theorem BodyCutSide.kept_iff {t u : ℝ} (s : BodyCutSide) (ht : t ∈ Icc (23 / 16 : ℝ) (25 / 16)) :
    bodyFaceCut s t u ≤ 0 ↔ match s with
      | .keepInside => u ≤ t
      | .keepOutside => t ≤ u := by
  cases s with
  | keepInside =>
    change (t-5/4)⁻¹*(u-t) ≤ 0 ↔ u ≤ t
    have hp : 0 < (t-5/4)⁻¹ := inv_pos.mpr (by linarith [ht.1])
    constructor
    · intro h
      by_contra! hn
      exact h.not_gt (mul_pos hp (sub_pos.mpr hn))
    · exact fun h => mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr h)
  | keepOutside =>
    change (t-7/4)⁻¹*(u-t) ≤ 0 ↔ t ≤ u
    have hn : (t-7/4)⁻¹ < 0 := inv_lt_zero.mpr (by linarith [ht.2])
    constructor
    · intro h
      by_contra! hh
      exact h.not_gt (mul_pos_of_neg_of_neg hn (sub_neg.mpr hh))
    · exact fun h => mul_nonpos_of_nonpos_of_nonneg hn.le (sub_nonneg.mpr h)

theorem BodyCutSide.face_zero_iff {t u : ℝ} (s : BodyCutSide)
    (ht : t ∈ Icc (23 / 16 : ℝ) (25 / 16)) : bodyFaceCut s t u = 0 ↔ u = t := by
  have h := (s.gap ht).1
  have hn : t - s.plateau ≠ 0 := abs_pos.mp (by linarith)
  simp [bodyFaceCut,hn,sub_eq_zero]

/-- The normalized near-zero strip is a protected band of the actual radial coordinate. -/
theorem BodyCutSide.middle_of_face {t u : ℝ} (s : BodyCutSide)
    (ht : t ∈ Icc (23 / 16 : ℝ) (25 / 16)) (hu : |bodyFaceCut s t u| ≤ 3 / 32) :
    u ∈ Ioo (11 / 8 : ℝ) (13 / 8) := by
  obtain ⟨hl,hh⟩ := s.gap ht
  have hpos : 0 < |t - s.plateau| := by linarith
  rw [bodyFaceCut,abs_mul,abs_inv,← div_eq_inv_mul] at hu
  have h := (div_le_iff₀ hpos).mp hu
  exact ⟨by linarith [(abs_le.mp (show |u-t| ≤ (3/32)*(5/16) by linarith)).1,ht.1],
    by linarith [(abs_le.mp (show |u-t| ≤ (3/32)*(5/16) by linarith)).2,ht.2]⟩

theorem face_first_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : BodyCutSide) (t : ℝ) (u : E → ℝ) (x : E) :
    fderiv ℝ (bodyFaceCut s t ∘ u) x = (t - s.plateau)⁻¹ • fderiv ℝ u x := by
  change fderiv ℝ ((t-s.plateau)⁻¹ • (fun y => u y - t)) x = _
  rw [fderiv_const_smul_field,Pi.smul_apply,fderiv_sub_const]

theorem face_second_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : BodyCutSide) (t : ℝ) (u : E → ℝ) (x : E) :
    fderiv ℝ (fderiv ℝ (bodyFaceCut s t ∘ u)) x =
      (t - s.plateau)⁻¹ • fderiv ℝ (fderiv ℝ u) x := by
  rw [show fderiv ℝ (bodyFaceCut s t ∘ u) = (t-s.plateau)⁻¹ • fderiv ℝ u from
    funext (face_first_derivative s t u),fderiv_const_smul_field,Pi.smul_apply]

end DifferentialGeometry.FourManifold
