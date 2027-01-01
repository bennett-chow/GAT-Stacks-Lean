/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Schwarzschild.CartesianMetric

/-! # The smooth centered tuple on the global Schwarzschild manifold -/

noncomputable section

open Bundle Manifold Set TopologicalSpace Metric
open scoped ContDiff Manifold RealInnerProductSpace

namespace DifferentialGeometry.Schwarzschild

theorem polarSq_eq (z : Model) : polarSq z = ‖polarL z‖ ^ 2 := by
  change ⟪polarL z,polarL z⟫ = _
  rw [real_inner_self_eq_norm_sq]

theorem cartRadius_eq (m : ℝ) (z : Model) :
    cartRadius m z = m + ‖planeL z‖ ^ 2 / (4 * m) := by
  change m + ⟪planeL z,planeL z⟫ / (4 * m) = _
  rw [real_inner_self_eq_norm_sq]

theorem polarL_ne_zero (z : chartDomain) : polarL z.val ≠ 0 := by
  have hz : 0 < polarSq z.val := z.property
  rw [polarSq_eq] at hz; aesop

def toCartesian (x : Point) : chartDomain :=
  ⟨WithLp.toLp 2 (x.plane,Real.exp x.axial • x.direction.val), by
    change 0 < polarSq _
    rw [polarSq_eq]
    change 0 < ‖Real.exp x.axial • x.direction.val‖ ^ 2
    simpa [norm_smul,abs_of_pos (Real.exp_pos _)] using sq_pos_of_pos (Real.exp_pos x.axial)⟩

def ofCartesian (z : chartDomain) : Point :=
  ⟨planeL z.val, ⟨‖polarL z.val‖⁻¹ • polarL z.val, by
      simp [norm_smul,
        norm_ne_zero_iff.mpr (polarL_ne_zero z)]⟩, Real.log ‖polarL z.val‖⟩

@[simp] theorem cartesian_left_inv (x : Point) : ofCartesian (toCartesian x) = x := by
  have hn : ‖(polarL (toCartesian x).val)‖ = Real.exp x.axial := by
    change ‖Real.exp x.axial • x.direction.val‖ = _
    simp [norm_smul,abs_of_pos (Real.exp_pos _)]
  refine Point.ext' ?_ ?_ ?_
  · rfl
  · apply Subtype.ext
    change _ • polarL (toCartesian x).val = _
    rw [hn]
    change (Real.exp x.axial)⁻¹ • (Real.exp x.axial • x.direction.val) = _
    simp [smul_smul]
  · change Real.log _ = _
    rw [hn,Real.log_exp]

@[simp] theorem cartesian_right_inv (z : chartDomain) : toCartesian (ofCartesian z) = z := by
  apply Subtype.ext
  apply (WithLp.equiv 2 (E2 × E3)).injective
  refine Prod.ext ?_ ?_
  · rfl
  change Real.exp (Real.log ‖polarL z.val‖) • (‖polarL z.val‖⁻¹ • polarL z.val) = _
  rw [Real.exp_log (norm_pos_iff.mpr (polarL_ne_zero z)),smul_smul]
  simp [norm_ne_zero_iff.mpr (polarL_ne_zero z)]
  rfl

def cartesianEquiv : Point ≃ chartDomain := ⟨toCartesian,ofCartesian,cartesian_left_inv,
  cartesian_right_inv⟩

theorem radius_ofCartesian (m : ℝ) (z : chartDomain) :
    radius m (ofCartesian z) = cartRadius m z.val := (cartRadius_eq m z.val).symm

def cartTuple (m : ℝ) (e : Direction) (z : chartDomain) : E3 := tuple m e (ofCartesian z)

theorem cartTuple_eq_zero_iff {m : ℝ} (hm : 0 < m) (hm1 : m < 1) (e : Direction)
    (z : chartDomain) (hz : ofCartesian z ∈ cylinder m) :
    cartTuple m e z = 0 ↔ z = toCartesian (boltPoint e 0) := by
  rw [cartTuple,tuple_eq_zero_iff_of_mem_cylinder hm hm1 e hz]
  exact cartesianEquiv.symm_apply_eq

@[simp] theorem cartTuple_bolt {m : ℝ} (hm : 0 < m) (e : Direction) (t : ℝ) :
    cartTuple m e (toCartesian (boltPoint e t)) = (m * t ^ 2) • e.val := by
  simp [cartTuple,tuple_bolt hm]

/-- The smooth formula in the ambient coordinate vector space. -/
def ambientTuple (m : ℝ) (e : Direction) (z : Model) : E3 :=
  amplitude m (cartRadius m z) • (‖polarL z‖⁻¹ • polarL z) -
    (m * (1 / 2 - (Real.log ‖polarL z‖) ^ 2 + primitive m (cartRadius m z))) • e.val

theorem cartTuple_eq (m : ℝ) (e : Direction) (z : chartDomain) :
    cartTuple m e z = ambientTuple m e z.val := by
  unfold cartTuple tuple ambientTuple
  rw [radius_ofCartesian]
  rfl

theorem contDiffOn_ambientTuple {m : ℝ} (hm : 0 < m) (e : Direction) :
    ContDiffOn ℝ ∞ (ambientTuple m e) chartDomain := by
  have hnorm : ContDiffOn ℝ ∞ (fun z : Model => ‖polarL z‖) chartDomain :=
    polarL.contDiff.contDiffOn.norm ℝ (fun z hz => polarL_ne_zero ⟨z,hz⟩)
  have hne (z : Model) (hz : z ∈ chartDomain) : ‖polarL z‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (polarL_ne_zero ⟨z,hz⟩)
  have hr := (contDiff_cartRadius m).contDiffOn (s := (chartDomain : Set Model))
  have hr' (z : Model) (_ : z ∈ chartDomain) : cartRadius m z / m ≠ 0 :=
    (div_pos (cartRadius_pos hm z) hm).ne'
  have hlog := (hr.div_const m).log hr'
  unfold ambientTuple amplitude primitive
  fun_prop (disch := first | assumption | exact hne _ ‹_› | exact hr' _ ‹_›)

theorem contMDiff_cartTuple {m : ℝ} (hm : 0 < m) (e : Direction) :
    ContMDiff 𝓘(ℝ,Model) 𝓘(ℝ,E3) ∞ (cartTuple m e) := by
  rw [show cartTuple m e = ambientTuple m e ∘ Subtype.val from funext (cartTuple_eq m e)]
  exact (contDiffOn_ambientTuple hm e).contMDiffOn.comp_contMDiff
    (contMDiff_subtype_val (I := 𝓘(ℝ,Model)) (U := chartDomain)) (fun z => z.property)

end DifferentialGeometry.Schwarzschild
