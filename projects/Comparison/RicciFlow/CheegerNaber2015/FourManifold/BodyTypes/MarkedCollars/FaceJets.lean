import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.MarkedCollars.Face

/-! Uniform smooth jets on both sides of the marked outer and excised inner necks. -/
noncomputable section
open Set Metric Filter Function
open scoped Topology ContDiff
namespace DifferentialGeometry.FourManifold

/-- Affine normalization multiplies the first two jets by a controlled constant. On
the entire near-zero strip the original transverse direction can be oriented to point
towards the excised end. -/
theorem bodyFaceCut_jet_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : BodyCutSide) {t : ℝ} (ht : t ∈ Icc (23 / 16 : ℝ) (25 / 16)) (f : E → ℝ) (x : E)
    {A B C d : ℝ} (hd : 0 ≤ d) (hA : ‖f x‖ ≤ A) (hB : ‖fderiv ℝ f x‖ ≤ B)
    (hC : ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ C)
    (htr : f x ∈ Ioo (11 / 8 : ℝ) (13 / 8) → ∃ w, ‖w‖ ≤ 1 ∧ d ≤ fderiv ℝ f x w) :
    let g := bodyFaceCut s t ∘ f
    ‖g x‖ ≤ 6 * (A+2) ∧ ‖fderiv ℝ g x‖ ≤ 6 * B ∧ ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ 6 * C ∧
      (|g x| ≤ 3 / 32 → ∃ w, ‖w‖ ≤ 1 ∧ d ≤ fderiv ℝ g x w) := by
  intro g
  let a := (t - s.plateau)⁻¹
  have hgap := s.gap ht
  have ha : 0 < |t - s.plateau| := by linarith [hgap.1]
  have hcoef : 1 ≤ |a| ∧ |a| ≤ 6 := by
    change _ ≤ |(t-s.plateau)⁻¹| ∧ |(t-s.plateau)⁻¹| ≤ _
    rw [abs_inv]
    constructor
    · apply (le_inv_comm₀ zero_lt_one ha).mpr
      rw [inv_one]; linarith [hgap.2]
    · apply (inv_le_comm₀ ha (by norm_num)).mpr
      norm_num; linarith [hgap.1]
  have htab : ‖t‖ ≤ 2 := by rw [Real.norm_of_nonneg (by linarith [ht.1])]; linarith [ht.2]
  have val : ‖g x‖ ≤ 6*(A+2) := calc
    _ = |a| * ‖f x-t‖ := norm_mul .. 
    _ ≤ _ := mul_le_mul hcoef.2 ((norm_sub_le _ _).trans (add_le_add hA htab))
      (norm_nonneg _) (by norm_num)
  refine ⟨val,?_,?_,fun hstrip => ?_⟩
  · rw [show g = bodyFaceCut s t ∘ f from rfl,face_first_derivative,norm_smul]
    exact mul_le_mul hcoef.2 hB (norm_nonneg _) (by norm_num)
  · rw [show g = bodyFaceCut s t ∘ f from rfl,face_second_derivative,norm_smul]
    exact mul_le_mul hcoef.2 hC (norm_nonneg _) (by norm_num)
  · obtain ⟨w,hw,hv⟩ := htr (s.middle_of_face ht hstrip)
    have hpos := hd.trans hv
    have hh := mul_le_mul_of_nonneg_right hcoef.1 hpos
    rw [one_mul] at hh
    by_cases hn : 0 ≤ a
    · refine ⟨w,hw,?_⟩
      change d ≤ fderiv ℝ (bodyFaceCut s t ∘ f) x w
      rw [face_first_derivative,smul_apply,smul_eq_mul]
      change d ≤ a * fderiv ℝ f x w
      simpa only [abs_of_nonneg hn] using hv.trans hh
    · refine ⟨-w,(norm_neg w).le.trans hw,?_⟩
      change d ≤ fderiv ℝ (bodyFaceCut s t ∘ f) x (-w)
      rw [face_first_derivative,smul_apply,map_neg,smul_eq_mul]
      have hv' := hv.trans hh
      rw [abs_of_neg (lt_of_not_ge hn)] at hv'
      simpa only [mul_neg,neg_mul] using hv'

end DifferentialGeometry.FourManifold
