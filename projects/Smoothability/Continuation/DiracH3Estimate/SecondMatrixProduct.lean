import Continuation.DiracH3Estimate.SecondMatrixJetBound

/-! Literal fixed-donor ordered second product identity and ordinary L2 bound.
Source IndexTheory 1e3d52bee7b706c1837b2b17510d2269b178a252,
IndexTheory/Index/SecondMatrixProduct.lean; import/header and whitespace only.
The coefficient bound is reused separately; donor resource overrides are omitted. -/
noncomputable section
namespace IndexTheory.Index.SecondMatrixProduct
open MeasureTheory Set
open scoped Topology ContDiff
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The actual second directional product rule, with inner direction v and
outer direction w. No mixed derivative of u is commuted or discarded. -/
theorem second_product_rule
    {B : E → F →L[ℝ] G} (hB : ContDiff ℝ ∞ B)
    {u : E → F} (hu : ContDiff ℝ ∞ u) (v w x : E) :
    fderiv ℝ (fun z => fderiv ℝ (fun y => B y (u y)) z v) x w =
      B x (fderiv ℝ (fun z => fderiv ℝ u z v) x w) +
      (fderiv ℝ B x w) (fderiv ℝ u x v) +
      (fderiv ℝ B x v) (fderiv ℝ u x w) +
      (fderiv ℝ (fun z => fderiv ℝ B z v) x w) (u x) := by
  have hdu : ContDiff ℝ ∞ (fun z => fderiv ℝ u z v) :=
    (hu.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)
  have hdB : ContDiff ℝ ∞ (fun z => fderiv ℝ B z v) :=
    (hB.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)
  have he : (fun z => fderiv ℝ (fun y => B y (u y)) z v) =
      fun z => B z (fderiv ℝ u z v) + (fderiv ℝ B z v) (u z) := by
    funext z
    rw [fderiv_clm_apply (hB.differentiable (by simp) z) (hu.differentiable (by simp) z)]
    rfl
  rw [he,fderiv_fun_add ((hB.clm_apply hdu).differentiable (by simp) x)
    ((hdB.clm_apply hu).differentiable (by simp) x),
    fderiv_clm_apply (hB.differentiable (by simp) x) (hdu.differentiable (by simp) x),
    fderiv_clm_apply (hdB.differentiable (by simp) x) (hu.differentiable (by simp) x)]
  simp only [add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]
  exact (add_assoc _ _ _).symm

/-- The genuine four-term product rule has an ordinary L2 bound in terms of
all input derivatives appearing in it. No completeness or Hilbert structure
is imposed on the normed target. -/
theorem second_product_toLp_le [MeasurableSpace E] {μ : Measure E}
    {B : E → F →L[ℝ] G} (hB : ContDiff ℝ ∞ B) (v w : E)
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ x, ‖B x‖ ≤ K ∧ ‖fderiv ℝ B x v‖ ≤ K ∧
      ‖fderiv ℝ B x w‖ ≤ K ∧ ‖fderiv ℝ (fun z => fderiv ℝ B z v) x w‖ ≤ K)
    {u : E → F} (hu : ContDiff ℝ ∞ u)
    (huL : MemLp u 2 μ)
    (hvL : MemLp (fun x => fderiv ℝ u x v) 2 μ)
    (hwL : MemLp (fun x => fderiv ℝ u x w) 2 μ)
    (hvwL : MemLp (fun x => fderiv ℝ (fun z => fderiv ℝ u z v) x w) 2 μ)
    (hprod : MemLp (fun x => fderiv ℝ (fun z => fderiv ℝ (fun y => B y (u y)) z v) x w) 2 μ) :
    ‖hprod.toLp _‖ ≤ K * (‖huL.toLp u‖ + ‖hvL.toLp _‖ + ‖hwL.toLp _‖ + ‖hvwL.toLp _‖) := by
  let du : Fin 3 → E → F := ![fun x => fderiv ℝ u x v,fun x => fderiv ℝ u x w,
    fun x => fderiv ℝ (fun z => fderiv ℝ u z v) x w]
  have hd (i : Fin 3) : MemLp (du i) 2 μ := by
    fin_cases i
    · exact hvL
    · exact hwL
    · exact hvwL
  have hbnd (x : E) :
      ‖fderiv ℝ (fun z => fderiv ℝ (fun y => B y (u y)) z v) x w‖ ≤
        K * (‖u x‖ + ∑ i, ‖du i x‖) := by
    rw [second_product_rule hB hu]
    have hb0 := ((B x).le_opNorm (fderiv ℝ (fun z => fderiv ℝ u z v) x w)).trans
      (mul_le_mul_of_nonneg_right (hbound x).1 (norm_nonneg _))
    have hb1 := ((fderiv ℝ B x w).le_opNorm (fderiv ℝ u x v)).trans
      (mul_le_mul_of_nonneg_right (hbound x).2.2.1 (norm_nonneg _))
    have hb2 := ((fderiv ℝ B x v).le_opNorm (fderiv ℝ u x w)).trans
      (mul_le_mul_of_nonneg_right (hbound x).2.1 (norm_nonneg _))
    have hb3 := ((fderiv ℝ (fun z => fderiv ℝ B z v) x w).le_opNorm (u x)).trans
      (mul_le_mul_of_nonneg_right (hbound x).2.2.2 (norm_nonneg _))
    have hn := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add hb0 hb1)) hb2)) hb3)
    apply hn.trans_eq
    simp only [du,Fin.sum_univ_succ,Fin.isValue,Matrix.cons_val_zero,Matrix.cons_val_succ,
      Fin.sum_univ_zero,add_zero]
    ring
  have hh := Spin4.DiracChartEstimate4.norm_toLp_le_of_norm_le_add_sum hK hprod huL hd hbnd
  simpa only [du,Fin.sum_univ_succ,Fin.isValue,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Fin.sum_univ_zero,add_zero,add_assoc] using hh

end IndexTheory.Index.SecondMatrixProduct
