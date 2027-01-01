/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Schwarzschild.BoltFiber
import DifferentialGeometry.Geometry.Metric.Construction.OpenCoefficients
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! # A global smooth Schwarzschild metric across the bolt in a single open chart

Write Y = exp(t) ω. The five-dimensional manifold is the open subset Y ≠ 0
of the Hilbert product of the bolt plane and the spherical-axial coordinates.
-/

noncomputable section

open Bundle Manifold Set TopologicalSpace
open scoped ContDiff Manifold RealInnerProductSpace

namespace DifferentialGeometry.Schwarzschild

abbrev Model := WithLp 2 (E2 × E3)

def planeL : Model →L[ℝ] E2 := WithLp.fstL 2 ℝ E2 E3
def polarL : Model →L[ℝ] E3 := WithLp.sndL 2 ℝ E2 E3

abbrev Form := Model →L[ℝ] Model →L[ℝ] ℝ

def planeForm : Form := (innerSL ℝ).bilinearComp planeL planeL
def polarForm : Form := (innerSL ℝ).bilinearComp polarL polarL

def polarSq (z : Model) : ℝ := polarForm z z
def cartRadius (m : ℝ) (z : Model) : ℝ := m + planeForm z z / (4 * m)

theorem contDiff_polarSq : ContDiff ℝ ∞ polarSq := by unfold polarSq; fun_prop

theorem contDiff_cartRadius (m : ℝ) : ContDiff ℝ ∞ (cartRadius m) := by
  unfold cartRadius; fun_prop

def chartDomain : Opens Model := ⟨{z | 0 < polarSq z},isOpen_lt continuous_const
  contDiff_polarSq.continuous⟩

theorem cartRadius_pos {m : ℝ} (hm : 0 < m) (z : Model) : 0 < cartRadius m z := by
  change 0 < m + ⟪planeL z,planeL z⟫ / (4 * m)
  exact add_pos_of_pos_of_nonneg hm (div_nonneg real_inner_self_nonneg (by positivity))

/-- The four blocks of the metric, using the flat inner products and
the outer products of the two radial covectors. -/
def cartMetricField (m : ℝ) (z : Model) : Form :=
  (m / cartRadius m z) • planeForm +
  ((cartRadius m z + m) / (4 * m ^ 2 * cartRadius m z)) •
    (ContinuousLinearMap.smulRightL ℝ Model (Model →L[ℝ] ℝ) (planeForm z) (planeForm z)) +
  (cartRadius m z ^ 2 / polarSq z) • polarForm +
  ((1 - cartRadius m z ^ 2) / polarSq z ^ 2) •
    (ContinuousLinearMap.smulRightL ℝ Model (Model →L[ℝ] ℝ) (polarForm z) (polarForm z))

theorem cartMetricField_apply (m : ℝ) (z v w : Model) :
    cartMetricField m z v w =
      m / cartRadius m z * ⟪planeL v,planeL w⟫ +
      (cartRadius m z + m) / (4 * m ^ 2 * cartRadius m z) *
        (⟪planeL z,planeL v⟫ * ⟪planeL z,planeL w⟫) +
      cartRadius m z ^ 2 / polarSq z * ⟪polarL v,polarL w⟫ +
      (1 - cartRadius m z ^ 2) / polarSq z ^ 2 *
        (⟪polarL z,polarL v⟫ * ⟪polarL z,polarL w⟫) := rfl

theorem cartMetricField_symm (m : ℝ) (z v w : Model) :
    cartMetricField m z v w = cartMetricField m z w v := by
  rw [cartMetricField_apply,cartMetricField_apply,real_inner_comm (planeL v) (planeL w),
    real_inner_comm (polarL v) (polarL w)]
  ring

theorem contDiffOn_cartMetricField {m : ℝ} (hm : 0 < m) :
    ContDiffOn ℝ ∞ (cartMetricField m) chartDomain := by
  have hr := (contDiff_cartRadius m).contDiffOn (s := (chartDomain : Set Model))
  have hs := contDiff_polarSq.contDiffOn (s := (chartDomain : Set Model))
  have hr' (z : Model) (_hz : z ∈ chartDomain) : cartRadius m z ≠ 0 := (cartRadius_pos hm z).ne'
  have hs' (z : Model) (hz : z ∈ chartDomain) : polarSq z ≠ 0 := (show 0 < polarSq z from hz).ne'
  have hP : ContDiffOn ℝ ∞ (fun z : Model => planeForm z) chartDomain :=
    planeForm.contDiff.contDiffOn
  have hY : ContDiffOn ℝ ∞ (fun z : Model => polarForm z) chartDomain :=
    polarForm.contDiff.contDiffOn
  let prod := ContinuousLinearMap.smulRightL ℝ Model (Model →L[ℝ] ℝ)
  have hSP := (prod.contDiff.contDiffOn.comp hP (mapsTo_univ _ _)).clm_apply hP
  have hSY := (prod.contDiff.contDiffOn.comp hY (mapsTo_univ _ _)).clm_apply hY
  have h₁ := (contDiffOn_const (c := m)).div hr hr'
  have h₂ := (hr.add (contDiffOn_const (c := m))).div
    ((contDiffOn_const (c := 4 * m ^ 2)).mul hr)
    (fun z hz => mul_ne_zero (by positivity : 4 * m ^ 2 ≠ 0) (hr' z hz))
  have h₃ := (hr.pow 2).div hs hs'
  have h₄ := ((contDiffOn_const (c := (1 : ℝ))).sub (hr.pow 2)).div (hs.pow 2)
    (fun z hz => pow_ne_zero _ (hs' z hz))
  exact (((h₁.smul contDiffOn_const).add (h₂.smul hSP)).add
    (h₃.smul contDiffOn_const)).add (h₄.smul hSY)

private theorem polar_part_pos {r s A d : ℝ} (hr : 0 < r) (hs : 0 < s) (hA : 0 < A)
    (hcs : d * d ≤ s * A) :
    0 < r ^ 2 / s * A + (1 - r ^ 2) / s ^ 2 * (d * d) := by
  have hid : r ^ 2 / s * A + (1 - r ^ 2) / s ^ 2 * (d * d) =
      (r ^ 2 * (s * A - d * d) + d * d) / s ^ 2 := by field_simp; ring
  rw [hid]
  apply div_pos _ (sq_pos_of_pos hs)
  by_cases hd : d = 0
  · rw [hd]; simpa using mul_pos (sq_pos_of_pos hr) (mul_pos hs hA)
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hcs))
    ((mul_self_pos (a := d)).mpr hd)

theorem cartMetricField_pos {m : ℝ} (hm : 0 < m) (z : Model) (hz : z ∈ chartDomain)
    (v : Model) (hv : v ≠ 0) : 0 < cartMetricField m z v v := by
  rw [cartMetricField_apply, add_assoc _ (_ * ⟪polarL v,polarL v⟫)]
  have hr := cartRadius_pos hm z
  have hs : 0 < polarSq z := hz
  have hc : 0 ≤ (cartRadius m z + m) / (4 * m ^ 2 * cartRadius m z) := by positivity
  have hplane : 0 ≤ m / cartRadius m z * ⟪planeL v,planeL v⟫ +
      (cartRadius m z + m) / (4 * m ^ 2 * cartRadius m z) *
        (⟪planeL z,planeL v⟫ * ⟪planeL z,planeL v⟫) :=
    add_nonneg (mul_nonneg (div_nonneg hm.le hr.le) real_inner_self_nonneg)
      (mul_nonneg hc (mul_self_nonneg _))
  by_cases hY : polarL v = 0
  · have hX : planeL v ≠ 0 := by
      intro h
      apply hv
      apply (WithLp.equiv 2 (E2 × E3)).injective
      exact Prod.ext h hY
    simp only [hY, inner_zero_right, mul_zero, add_zero]
    exact add_pos_of_pos_of_nonneg
      (mul_pos (div_pos hm hr) (real_inner_self_pos.mpr hX)) (mul_nonneg hc (mul_self_nonneg _))
  exact add_pos_of_nonneg_of_pos hplane (polar_part_pos hr hs (real_inner_self_pos.mpr hY)
    (real_inner_mul_inner_self_le (polarL z) (polarL v)))

/-- The global smooth metric on a single open five-dimensional manifold.
No point over the original bolt plane zero has been excised. -/
theorem exists_cartesianMetric {m : ℝ} (hm : 0 < m) :
    ∃ g : SmoothRiemannianMetric 𝓘(ℝ, Model) chartDomain, ∀ x v w,
      g.inner x v w = cartMetricField m x.val v w :=
  Geometry.exists_smoothMetric_of_contDiffOn_bilinearField chartDomain (cartMetricField m)
    (fun z _ => cartMetricField_symm m z) (cartMetricField_pos hm) (contDiffOn_cartMetricField hm)

/-- The globally defined smooth Schwarzschild product metric. -/
def metric (m : ℝ) (hm : 0 < m) := (exists_cartesianMetric hm).choose

theorem metric_inner {m : ℝ} (hm : 0 < m) (x : chartDomain) (v w : Model) :
    (metric m hm).inner x v w = cartMetricField m x.val v w :=
  (exists_cartesianMetric hm).choose_spec x v w

end DifferentialGeometry.Schwarzschild
