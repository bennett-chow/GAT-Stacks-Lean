/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.RadialIntegralSmoothness
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Actual normalized radial transport solutions

The positive integrating factor is a literal exponential of a double radial
integral of the input derivative. This removes the apparent quotient at the
origin. The inhomogeneous solution is its literal weighted radial integral.

Joint smooth input gives joint smooth output on open parameter domains and
an open star-convex radial domain. Actual radial equations need only C1 of
the scalar coefficient, its value zero at the origin, and continuity of the
source. This module supplies no geometric coefficient or heat residual.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
open DifferentialGeometry.Integral

namespace RadialTransport
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual smooth radial logarithmic primitive, written without a singular quotient. -/
private def primitive (B : E → ℝ) (v : E) : ℝ :=
  (radialIntegral 0 (radialIntegral 0 (fderiv ℝ B)) v) v

private theorem radial_derivative_integral {B : E → ℝ} {U : Set E}
    (hU : IsOpen U) (hstar : StarConvex ℝ 0 U) (hB : ContDiffOn ℝ 1 B U)
    {v : E} (hv : v ∈ U) : (radialIntegral 0 (fderiv ℝ B) v) v = B v - B 0 := by
  have hcont : ContinuousOn (fun t : ℝ => fderiv ℝ B (t • v)) (Icc (0 : ℝ) 1) :=
    (hB.continuousOn_fderiv_of_isOpen hU le_rfl).comp
      (continuous_id.smul continuous_const).continuousOn
      (fun t ht => hstar.smul_mem hv ht.1 ht.2)
  have hint : IntervalIntegrable (fun t : ℝ => fderiv ℝ B (t • v)) volume 0 1 :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le zero_le_one] using hcont)
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun t : ℝ => B (t • v)) (fderiv ℝ B (t • v) v) t := by
    have hh := (hB.contDiffAt (hU.mem_nhds (hstar.smul_mem hv ht.1 ht.2))).differentiableAt
      (by norm_num)
    simpa only [one_smul, Function.comp_def, id_eq] using
      hh.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).smul_const v)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (fun t ht => hd t (by simpa only [uIcc_of_le zero_le_one] using ht))
    (ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le zero_le_one] using
      (hcont.clm_apply (continuousOn_const (c := v)))))
  simp only [one_smul, zero_smul] at hFTC
  simpa only [radialIntegral, pow_zero, one_smul,
    ContinuousLinearMap.intervalIntegral_apply hint] using hFTC

/-- Actual radial derivative of the regularized primitive. -/
private theorem hasDerivAt_primitive_smul {B : E → ℝ} {U : Set E}
    (hU : IsOpen U) (hstar : StarConvex ℝ 0 U) (hB : ContDiffOn ℝ 1 B U)
    {v : E} (hv : v ∈ U) :
    HasDerivAt (fun t : ℝ => primitive B (t • v)) (B v - B 0) 1 := by
  have hC : ContinuousOn (radialIntegral 0 (fderiv ℝ B)) U :=
    continuousOn_radialIntegral 0 hstar (hB.continuousOn_fderiv_of_isOpen hU le_rfl)
  have hd := (hasDerivAt_radialIntegral_smul 0 hU hstar hC hv).clm_apply
    ((hasDerivAt_id (1 : ℝ)).smul_const v)
  convert hd using 1
  · ext t
    rfl
  · simp only [id_eq, one_smul, Nat.cast_zero, zero_add, sub_apply]
    rw [radial_derivative_integral hU hstar hB hv]
    ring

/-- The actual normalized positive integrating factor. -/
def integratingFactor (B : E → ℝ) (v : E) : ℝ :=
  Real.exp (-(radialIntegral 0 (radialIntegral 0 (fderiv ℝ B)) v) v)

/-- The actual integrating factor is normalized at the radial origin. -/
@[simp] theorem integratingFactor_zero (B : E → ℝ) : integratingFactor B 0 = 1 := by
  simp [integratingFactor]

/-- The actual exponential integrating factor is strictly positive. -/
theorem integratingFactor_pos (B : E → ℝ) (v : E) : 0 < integratingFactor B v := Real.exp_pos _

/-- The actual integrating factor solves the homogeneous radial equation. -/
theorem hasDerivAt_integratingFactor_smul {B : E → ℝ} {U : Set E}
    (hU : IsOpen U) (hstar : StarConvex ℝ 0 U) (hB : ContDiffOn ℝ 1 B U)
    (hB0 : B 0 = 0) {v : E} (hv : v ∈ U) :
    HasDerivAt (fun t : ℝ => integratingFactor B (t • v)) (-B v * integratingFactor B v) 1 := by
  simpa only [integratingFactor, primitive, Pi.neg_apply, one_smul, hB0, sub_zero, mul_comm] using
    (hasDerivAt_primitive_smul hU hstar hB hv).neg.exp

section Parameter
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {S : Set P} {U : Set E} (hS : IsOpen S) (hU : IsOpen U)
  (hstar : StarConvex ℝ 0 U) {B : P → E → ℝ}
  (hB : ContDiffOn ℝ ∞ (Function.uncurry B) (S ×ˢ U))

include hS hU hstar hB in
private theorem contDiffOn_primitive_joint :
    ContDiffOn ℝ ∞ (fun z : P × E => primitive (B z.1) z.2) (S ×ˢ U) := by
  have hfd : ContDiffOn ℝ ∞ (fun z : P × E => fderiv ℝ (B z.1) z.2) (S ×ˢ U) := by
    intro z hz
    apply ContDiffAt.contDiffWithinAt
    have hb : ContDiffAt ℝ ∞ (Function.uncurry B) z :=
      hB.contDiffAt ((hS.prod hU).mem_nhds hz)
    have hh : ContDiffAt ℝ ∞ (fun w : (P × E) × E => B w.1.1 w.2) (z, z.2) := by
      simpa only [Function.comp_def, Function.uncurry] using
        hb.comp (z, z.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    exact hh.fderiv contDiffAt_snd (by simp)
  have hC := contDiffOn_radialIntegral_joint (⊤ : ℕ∞) 0 hS hU hstar
    (f := fun p v => fderiv ℝ (B p) v) hfd
  have hD := contDiffOn_radialIntegral_joint (⊤ : ℕ∞) 0 hS hU hstar
    (f := fun p v => radialIntegral 0 (fderiv ℝ (B p)) v) hC
  exact hD.clm_apply contDiffOn_snd

include hS hU hstar hB in
/-- Actual joint smooth input gives a joint smooth integrating factor. -/
theorem contDiffOn_integratingFactor_joint :
    ContDiffOn ℝ ∞ (fun z : P × E => integratingFactor (B z.1) z.2) (S ×ˢ U) :=
  (contDiffOn_primitive_joint hS hU hstar hB).neg.exp

/-- The actual inhomogeneous transport solution with weight k+1. -/
def solution (k : ℕ) (B F : E → ℝ) (v : E) : ℝ :=
  integratingFactor B v * radialIntegral k (fun w => F w / integratingFactor B w) v

/-- The inhomogeneous integral has the prescribed diagonal value. -/
@[simp] theorem solution_zero (k : ℕ) (B F : E → ℝ) :
    solution k B F 0 = F 0 / (k + 1 : ℝ) := by
  simp [solution, radialIntegral_zero, smul_eq_mul, div_eq_mul_inv, mul_comm]

include hS hU hstar hB in
/-- Actual joint smooth inputs give a joint smooth inhomogeneous solution. -/
theorem contDiffOn_solution_joint (k : ℕ) {F : P → E → ℝ}
    (hF : ContDiffOn ℝ ∞ (Function.uncurry F) (S ×ˢ U)) :
    ContDiffOn ℝ ∞ (fun z : P × E => solution k (B z.1) (F z.1) z.2) (S ×ˢ U) := by
  have hfac := contDiffOn_integratingFactor_joint hS hU hstar hB
  have hquot := hF.div hfac (fun z _ => ne_of_gt (integratingFactor_pos _ _))
  have hI := contDiffOn_radialIntegral_joint (⊤ : ℕ∞) k hS hU hstar
    (f := fun p v => F p v / integratingFactor (B p) v) hquot
  exact hfac.mul hI

end Parameter

/-- The actual integral solves the inhomogeneous radial equation with weight k+1. -/
theorem hasDerivAt_solution_smul (k : ℕ) {B F : E → ℝ} {U : Set E}
    (hU : IsOpen U) (hstar : StarConvex ℝ 0 U) (hB : ContDiffOn ℝ 1 B U)
    (hF : ContinuousOn F U) (hB0 : B 0 = 0) {v : E} (hv : v ∈ U) :
    HasDerivAt (fun t : ℝ => solution k B F (t • v))
      (F v - (B v + (k + 1 : ℝ)) * solution k B F v) 1 := by
  have hC := continuousOn_radialIntegral 0 hstar
    (hB.continuousOn_fderiv_of_isOpen hU le_rfl)
  have hD := continuousOn_radialIntegral 0 hstar hC
  have hfac : ContinuousOn (integratingFactor B) U :=
    Real.continuous_exp.comp_continuousOn (hD.clm_apply continuousOn_id).neg
  have hI := hasDerivAt_radialIntegral_smul k hU hstar
    (hF.div hfac (fun v _ => ne_of_gt (integratingFactor_pos _ _))) hv
  have hd := (hasDerivAt_integratingFactor_smul hU hstar hB hB0 hv).mul hI
  convert hd using 1
  · ext t
    rfl
  · simp only [one_smul, solution, smul_eq_mul, Pi.div_apply]
    change F v - (B v + (k + 1 : ℝ)) *
      (integratingFactor B v * radialIntegral k (F / integratingFactor B) v) =
      -B v * integratingFactor B v * radialIntegral k (F / integratingFactor B) v +
        integratingFactor B v * (F v / integratingFactor B v -
          (k + 1 : ℝ) * radialIntegral k (F / integratingFactor B) v)
    have hn := ne_of_gt (integratingFactor_pos B v)
    field_simp
    ring

end RadialTransport
