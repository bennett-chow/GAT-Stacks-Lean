/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Connection.ConnectionForm.Curvature
import Mathlib.Analysis.ODE.Gronwall

/-! # Variation of a parallel field in a local frame

The connection form on a parameter domain can be the pullback of a bundle
connection by a family of paths. The directions below are constant parameter
vectors. A parallel field in the first direction acquires a transverse
covariant derivative forced by the curvature.
-/

noncomputable section

open Filter Set
open scoped Topology ContDiff

namespace DifferentialGeometry.Geometry.Connection

variable {P E V : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Commute the two derivatives of a field which is parallel in direction X. -/
theorem connectionFormCovDeriv_variation_of_parallel
    {A : P → P →L[ℝ] V →L[ℝ] V} {v : P → V} {p : P} (X Y : P)
    (hA : DifferentiableAt ℝ A p) (hv : ContDiffAt ℝ 2 v p)
    (hpar : connectionFormCovDeriv A v X =ᶠ[𝓝 p] 0) :
    connectionFormCovDeriv A (connectionFormCovDeriv A v Y) X p =
      connectionFormCurvature A p X Y (v p) := by
  have hzero : connectionFormCovDeriv A (connectionFormCovDeriv A v X) Y p = 0 := by
    change fderiv ℝ (connectionFormCovDeriv A v X) p Y + A p Y (connectionFormCovDeriv A v X p) = 0
    rw [hpar.fderiv_eq, hpar.eq_of_nhds]
    simp
  simpa only [hzero, sub_zero] using connectionFormCovDeriv_commutator hA hv X Y

/-- For a pulled-back connection the forcing is the curvature on the two
velocities of the family of paths. -/
theorem pullbackConnectionForm_variation_of_parallel
    {C : E → E →L[ℝ] V →L[ℝ] V} {F : P → E} {v : P → V} {p : P} (X Y : P)
    (hC : DifferentiableAt ℝ C (F p)) (hF : ContDiffAt ℝ 2 F p)
    (hv : ContDiffAt ℝ 2 v p)
    (hpar : connectionFormCovDeriv (pullbackConnectionForm C F) v X =ᶠ[𝓝 p] 0) :
    connectionFormCovDeriv (pullbackConnectionForm C F)
        (connectionFormCovDeriv (pullbackConnectionForm C F) v Y) X p =
      connectionFormCurvature C (F p) (fderiv ℝ F p X) (fderiv ℝ F p Y) (v p) := by
  have hA : DifferentiableAt ℝ (pullbackConnectionForm C F) p := by
    exact (hC.comp p (hF.differentiableAt (by norm_num))).clm_comp
      ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
  rw [connectionFormCovDeriv_variation_of_parallel X Y hA hv hpar,
    connectionFormCurvature_pullback hC hF]

/-- On a segment of the parameter domain, flatness and one zero initial
transverse derivative force the transverse derivative to vanish throughout. -/
theorem connectionFormCovDeriv_transverse_eq_zero_of_flat
    {A : P → P →L[ℝ] V →L[ℝ] V} {v : P → V}
    (p X Y : P) {T : ℝ}
    (hA : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ A (p + t • X))
    (hv : ∀ t ∈ Icc 0 T, ContDiffAt ℝ 2 v (p + t • X))
    (hpar : ∀ t ∈ Ico 0 T, connectionFormCovDeriv A v X =ᶠ[𝓝 (p + t • X)] 0)
    (hflat : ∀ t ∈ Ico 0 T, connectionFormCurvature A (p + t • X) X Y (v (p + t • X)) = 0)
    (hinit : connectionFormCovDeriv A v Y p = 0) :
    ∀ t ∈ Icc 0 T, connectionFormCovDeriv A v Y (p + t • X) = 0 := by
  let line (t : ℝ) := p + t • X
  let w := connectionFormCovDeriv A v Y
  have hline (t : ℝ) : HasDerivAt line X t := by
    simpa [line] using ((hasDerivAt_id t).smul_const X).const_add p
  have hdw (t : ℝ) (ht : t ∈ Icc 0 T) : DifferentiableAt ℝ w (line t) := by
    have hs := hv t ht
    have hDv := (hs.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    exact (hDv.clm_apply (differentiableAt_const Y)).add
      (((hA t ht).clm_apply (differentiableAt_const Y)).clm_apply
        (hs.differentiableAt (by norm_num)))
  have hAw : ContinuousOn (fun t => ‖A (line t) X‖) (Icc 0 T) := by
    intro t ht
    have hc : ContinuousAt (fun z => A z X) (line t) :=
      ((hA t ht).clm_apply (differentiableAt_const X)).continuousAt
    exact (hc.comp (hline t).continuousAt).norm.continuousWithinAt
  obtain ⟨K, hK⟩ := isCompact_Icc.bddAbove_image hAw
  have hODE (t : ℝ) (ht : t ∈ Ico 0 T) :
      HasDerivAt (fun s => w (line s)) (-A (line t) X (w (line t))) t := by
    have ht' := Ico_subset_Icc_self ht
    have hz := connectionFormCovDeriv_variation_of_parallel X Y (hA t ht') (hv t ht') (hpar t ht)
    rw [hflat t ht] at hz
    change fderiv ℝ w (line t) X + A (line t) X (w (line t)) = 0 at hz
    rw [← add_eq_zero_iff_eq_neg.mp hz]
    exact (hdw t ht').hasFDerivAt.comp_hasDerivAt t (hline t)
  apply eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f' := fun t => -A (line t) X (w (line t))) (K := K)
  · intro t ht
    exact ((hdw t ht).continuousAt.comp (hline t).continuousAt).continuousWithinAt
  · intro t ht
    exact (hODE t ht).hasDerivWithinAt
  · simpa [line, w] using hinit
  · intro t ht
    rw [norm_neg]
    exact ((A (line t) X).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (hK (mem_image_of_mem _ (Ico_subset_Icc_self ht))) (norm_nonneg _))

end DifferentialGeometry.Geometry.Connection
