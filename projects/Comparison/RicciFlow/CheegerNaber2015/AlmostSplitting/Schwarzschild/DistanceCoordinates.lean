/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Schwarzschild.CartesianTuple
import DifferentialGeometry.Geometry.Metric.CompleteMetricExists
import DifferentialGeometry.Geometry.Metric.CurveSpeed
import DifferentialGeometry.Topology.Manifold.OpenSubtype

/-! # Distance control from the Schwarzschild radial and axial coordinates -/

noncomputable section

open Bundle Manifold Set TopologicalSpace
open scoped ContDiff Manifold RealInnerProductSpace ENNReal

namespace DifferentialGeometry.Schwarzschild

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- Axial coordinate in the global chart Y = exp(t) ω. -/
def ambientAxial (z : Model) : ℝ := Real.log (polarSq z) / 2

def axial (z : chartDomain) : ℝ := ambientAxial z.val

theorem axial_eq (z : chartDomain) : axial z = (ofCartesian z).axial := by
  change Real.log (polarSq z.val) / 2 = Real.log _
  rw [polarSq_eq,Real.log_pow]; ring

theorem contMDiff_axial : ContMDiff 𝓘(ℝ,Model) 𝓘(ℝ) ∞ axial := by
  have h : ContDiffOn ℝ ∞ ambientAxial chartDomain :=
    (contDiff_polarSq.contDiffOn.log (fun z hz => (show 0 < polarSq z from hz).ne')).div_const 2
  exact h.contMDiffOn.comp_contMDiff (contMDiff_subtype_val (U := chartDomain))
    (fun z => z.property)

theorem contMDiff_radius (m : ℝ) :
    ContMDiff 𝓘(ℝ,Model) 𝓘(ℝ) ∞ (fun z : chartDomain => cartRadius m z.val) :=
  (contDiff_cartRadius m).contMDiff.comp (contMDiff_subtype_val (U := chartDomain))

private theorem mvfderiv_restrict {F : Model → ℝ} {D : Model →L[ℝ] ℝ} {z : chartDomain}
    (h : HasFDerivAt F D z.val) (v : Model) :
    mvfderiv (I := 𝓘(ℝ,Model)) (fun z : chartDomain => F z.val) z v = D v := by
  change mfderiv 𝓘(ℝ,Model) 𝓘(ℝ) (F ∘ Subtype.val) z v = _
  rw [mfderiv_comp _ h.differentiableAt.mdifferentiableAt ((contMDiff_subtype_val
    (I := 𝓘(ℝ,Model)) (U := chartDomain) (n := ∞)).mdifferentiableAt (by simp))]
  change mfderiv 𝓘(ℝ,Model) 𝓘(ℝ) F z.val (mfderiv 𝓘(ℝ,Model) 𝓘(ℝ,Model) Subtype.val z v) = _
  rw [mfderiv_eq_fderiv,h.fderiv]
  change D (mfderiv 𝓘(ℝ,Model) 𝓘(ℝ,Model) Subtype.val z v) = D v
  exact congrArg D (mfderiv_subtype_val_apply (I := 𝓘(ℝ,Model)) chartDomain z v)

theorem mvfderiv_axial (z : chartDomain) (v : Model) :
    mvfderiv (I := 𝓘(ℝ,Model)) axial z v = ⟪polarL z.val,polarL v⟫ / polarSq z.val := by
  have hs : 0 < polarSq z.val := z.property
  have hd := (polarL.hasFDerivAt (x := z.val)).norm_sq
  rw [← funext polarSq_eq] at hd
  have hh := ((Real.hasDerivAt_log hs.ne').div_const 2).comp_hasFDerivAt z.val hd
  refine (mvfderiv_restrict hh v).trans ?_
  simp [ContinuousLinearMap.comp_apply,div_eq_mul_inv]
  ring

theorem mvfderiv_radius (m : ℝ) (z : chartDomain) (v : Model) :
    mvfderiv (I := 𝓘(ℝ,Model)) (fun z : chartDomain => cartRadius m z.val) z v =
      ⟪planeL z.val,planeL v⟫ / (2 * m) := by
  have hd := (((hasDerivAt_id _).div_const (4 * m)).const_add m).comp_hasFDerivAt z.val
    (planeL.hasFDerivAt (x := z.val)).norm_sq
  rw [show cartRadius m = _ from funext (cartRadius_eq m)]
  refine (mvfderiv_restrict hd v).trans ?_
  simp [ContinuousLinearMap.comp_apply,div_eq_mul_inv]
  ring

theorem metric_inner_decompose {m : ℝ} (hm : 0 < m) (z : chartDomain) (v : Model) :
    (metric m hm).inner z v v =
      m / cartRadius m z.val * ‖planeL v‖ ^ 2 +
      ((cartRadius m z.val + m) / (4 * m ^ 2 * cartRadius m z.val)) * ⟪planeL z.val,planeL v⟫ ^ 2 +
      cartRadius m z.val ^ 2 / polarSq z.val ^ 2 *
        (polarSq z.val * ‖polarL v‖ ^ 2 - ⟪polarL z.val,polarL v⟫ ^ 2) +
      (⟪polarL z.val,polarL v⟫ / polarSq z.val) ^ 2 := by
  have hs : 0 < polarSq z.val := z.property
  rw [metric_inner,cartMetricField_apply,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  field_simp [hs.ne',(cartRadius_pos hm z.val).ne']; ring

private theorem polar_remainder_nonneg (z : chartDomain) (v : Model) :
    0 ≤ polarSq z.val * ‖polarL v‖ ^ 2 - ⟪polarL z.val,polarL v⟫ ^ 2 := by
  rw [sub_nonneg,sq,← real_inner_self_eq_norm_sq]
  exact real_inner_mul_inner_self_le _ _

theorem axial_dist_lower {m : ℝ} (hm : 0 < m) (x y : chartDomain) :
    ENNReal.ofReal |axial x - axial y| ≤ riemannianEDistOf (metric m hm) x y := by
  apply ofReal_abs_sub_le_riemannianEDistOf _ _ contMDiff_axial _ x y
  intro z v
  rw [mvfderiv_axial z v,metric_inner_decompose hm z v]
  have hs : 0 < polarSq z.val := z.property
  have hr := cartRadius_pos hm z.val
  have h := polar_remainder_nonneg z v
  rw [← sq]
  exact le_add_of_nonneg_left (by positivity)

theorem radius_dist_lower {m : ℝ} (hm : 0 < m) (x y : chartDomain) :
    ENNReal.ofReal |cartRadius m x.val - cartRadius m y.val| ≤
      riemannianEDistOf (metric m hm) x y := by
  apply ofReal_abs_sub_le_riemannianEDistOf _ _ (contMDiff_radius m) _ x y
  intro z v
  rw [mvfderiv_radius m z v, metric_inner_decompose hm z v,← sq]
  have hs : 0 < polarSq z.val := z.property
  have hr := cartRadius_pos hm z.val
  have h := polar_remainder_nonneg z v
  have ha : (⟪planeL z.val,planeL v⟫ / (2 * m)) ^ 2 ≤
      (cartRadius m z.val + m) / (4 * m ^ 2 * cartRadius m z.val) *
        ⟪planeL z.val,planeL v⟫ ^ 2 := by
    field_simp
    nlinarith [mul_nonneg hm.le (sq_nonneg ⟪planeL z.val,planeL v⟫)]
  linarith only [ha,show 0 ≤ m / cartRadius m z.val * ‖planeL v‖ ^ 2 by positivity,
    show 0 ≤ cartRadius m z.val ^ 2 / polarSq z.val ^ 2 *
      (polarSq z.val * ‖polarL v‖ ^ 2 - ⟪polarL z.val,polarL v⟫ ^ 2) by positivity,
    sq_nonneg (⟪polarL z.val,polarL v⟫ / polarSq z.val)]

end DifferentialGeometry.Schwarzschild
