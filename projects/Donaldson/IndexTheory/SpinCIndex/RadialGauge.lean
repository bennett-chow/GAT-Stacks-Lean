import IndexTheory.SpinCIndex.CoordinateGradedSource
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Module

/-!
# Radial gauge jets and vanishing of a closed radial one-form

The statements apply to actual Banach-valued one-forms in a fixed coordinate
model. They use the identity b(y)(y)=0 as a germ or on a star-shaped domain.
The centre value and antisymmetric first jet are derived from that identity.

For the spinor application, the real complex supertrace of the original radial
connection is a closed scalar one-form once its curvature has zero graded
trace and the same grading is parallel. The last result then proves its field
vanishing without assuming the radial frame change is Spin-c-valued. The
original radial transport and curvature comparisons are separate producers.
-/

noncomputable section
open Filter Set
open scoped Topology

namespace IndexTheory.SpinCIndex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Differentiating the actual radial gauge identity keeps both the derivative
of the one-form and the derivative of its radial argument. -/
theorem radial_oneForm_fderiv_identity {b : E → E →L[ℝ] F} {x : E}
    (hb : DifferentiableAt ℝ b x) (hr : (fun y => b y y) =ᶠ[𝓝 x] fun _ => 0)
    (X : E) : fderiv ℝ b x X x + b x X = 0 := by
  have hd := (hb.hasFDerivAt.clm_apply (hasFDerivAt_id x)).fderiv
  change fderiv ℝ (fun y => b y y) x = _ at hd
  rw [hr.fderiv_eq, fderiv_fun_const] at hd
  have h := congrArg (fun L : E →L[ℝ] F => L X) hd
  simpa only [zero_apply, Pi.zero_apply, id_eq, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.flip_apply, add_comm] using h.symm

/-- A differentiable one-form in radial gauge vanishes at the centre. -/
theorem radial_oneForm_zero_center {b : E → E →L[ℝ] F}
    (hb : DifferentiableAt ℝ b 0) (hr : (fun y => b y y) =ᶠ[𝓝 (0 : E)] fun _ => 0) :
    b 0 = 0 := by
  ext X
  simpa using radial_oneForm_fderiv_identity hb hr X

/-- The first connection jet at a radial centre is antisymmetric. This is
derived by taking the second derivative of the actual radial gauge identity. -/
theorem radial_oneForm_first_jet_antisymm {b : E → E →L[ℝ] F}
    (hb : ContDiffAt ℝ 2 b 0) (hr : (fun y => b y y) =ᶠ[𝓝 (0 : E)] fun _ => 0)
    (X Y : E) : fderiv ℝ b 0 X Y + fderiv ℝ b 0 Y X = 0 := by
  have hb0 := radial_oneForm_zero_center (hb.differentiableAt (by norm_num)) hr
  have hh := fderiv_fderiv_bilinear_of_zero
    (ContinuousLinearMap.id ℝ (E →L[ℝ] F)) hb (contDiffAt_id (𝕜 := ℝ)) hb0
    (show id (0 : E) = 0 from rfl) X Y
  change fderiv ℝ (fderiv ℝ (fun y => b y y)) 0 X Y = _ at hh
  rw [hr.fderiv.fderiv_eq] at hh
  simpa using hh.symm

/-- Once the original curvature at the centre is the antisymmetrized first
jet, radial gauge gives exactly one half of that curvature. The zeroth-order
connection commutator has already vanished by the centre-value identity. -/
theorem radial_oneForm_first_jet_half_curvature {b : E → E →L[ℝ] F}
    (hb : ContDiffAt ℝ 2 b 0) (hr : (fun y => b y y) =ᶠ[𝓝 (0 : E)] fun _ => 0)
    (Ω : E → E → F)
    (hΩ : ∀ X Y, Ω X Y = fderiv ℝ b 0 X Y - fderiv ℝ b 0 Y X)
    (X Y : E) : fderiv ℝ b 0 X Y = (1 / 2 : ℝ) • Ω X Y := by
  have ha := radial_oneForm_first_jet_antisymm hb hr X Y
  have hs : fderiv ℝ b 0 Y X = -fderiv ℝ b 0 X Y := eq_neg_of_add_eq_zero_right ha
  rw [hΩ, hs, sub_neg_eq_add]
  module

/-- A C¹ closed one-form in radial gauge vanishes on its entire star-shaped
domain. The proof differentiates t times b(t x)(X) and applies the mean value
estimate on [0,1]; it does not posit a primitive or use an unjustified limit. -/
theorem radial_closed_oneForm_eq_zero {b : E → E →L[ℝ] F} {U : Set E}
    (hU : IsOpen U) (hstar : StarConvex ℝ 0 U)
    (hb : ContDiffOn ℝ 1 b U) (hr : ∀ y ∈ U, b y y = 0)
    (hclosed : ∀ y ∈ U, ∀ X Y, fderiv ℝ b y X Y = fderiv ℝ b y Y X)
    {x : E} (hx : x ∈ U) : b x = 0 := by
  ext X
  have hEuler (y : E) (hy : y ∈ U) : fderiv ℝ b y y X + b y X = 0 := by
    have hg : (fun z => b z z) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [hU.mem_nhds hy] with z hz
      exact hr z hz
    rw [← hclosed y hy X y]
    exact radial_oneForm_fderiv_identity
      ((hb.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)) hg X
  let f : ℝ → F := fun t => t • b (t • x) X
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt f 0 t := by
    have hy : t • x ∈ U := hstar.smul_mem hx ht.1 ht.2
    have hbd := (hb.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)
    have hpath : HasDerivAt (fun s : ℝ => s • x) x t := by
      simpa only [one_smul, id_eq] using (hasDerivAt_id t).smul_const x
    have hbpath := hbd.hasFDerivAt.comp_hasDerivAt t hpath
    have heval := hbpath.clm_apply (hasDerivAt_const t X)
    have hprod := (hasDerivAt_id t).smul heval
    change HasDerivAt f _ t at hprod
    have he := hEuler (t • x) hy
    simp only [map_smul, smul_apply] at he
    simpa only [id_eq, Function.comp_def, map_zero, add_zero,
      one_smul, he] using hprod
  have hh := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hd t ht).hasDerivWithinAt) (fun _ _ => by simp : ∀ t ∈ Icc (0 : ℝ) 1, ‖(0 : F)‖ ≤ 0)
    (show (0 : ℝ) ∈ Icc 0 1 by norm_num) (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
  have heq : f 1 = f 0 := sub_eq_zero.mp (norm_eq_zero.mp (by simpa using hh))
  simpa [f] using heq

end IndexTheory.SpinCIndex
