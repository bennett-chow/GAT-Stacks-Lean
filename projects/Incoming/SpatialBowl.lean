/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialReflectionInputs
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPullback

/-! # Reflected disk and quadratic majorant -/

noncomputable section

open Filter Set Metric
open DifferentialGeometry.PDE.RicciFlow
open FCapacityCanonicalApproximation
open scoped Manifold ContDiff Topology

namespace MMPCheck.Projective

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

open ContinuousLinearMap Complex
open private disk_hessian_sum from RicciFlow.Geometry.Flow.RicciFlow.NativeStrictDisk
open private real_chain from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPullback

private def reflection : ℂ →L[ℝ] ℂ := -(conjCLE : ℂ →L[ℝ] ℂ)

private theorem refl_trace (u : ℂ → ℝ) (z : ℂ)
    (hu : ContDiffAt ℝ 2 u (reflection z)) :
    spatialPlaneTrace (u ∘ reflection) z 1 = spatialPlaneTrace u (reflection z) 1 := by
  have h := real_chain reflection u z
  have df : fderiv ℝ reflection = fun _ => reflection := funext fun _ =>
    reflection.hasFDerivAt.fderiv
  have one : reflection 1 = -1 := by simp [reflection]
  have im : reflection Complex.I = Complex.I := by simp [reflection]
  unfold spatialPlaneTrace
  rw [smul_eq_mul, mul_one, h 1 reflection.contDiff.contDiffAt hu,
    h Complex.I reflection.contDiff.contDiffAt hu, df, fderiv_fun_const, one, im]
  simp

private theorem trace_linear (a b : ℝ) {f g : ℂ → ℝ} {z : ℂ}
    (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) :
    spatialPlaneTrace (a • f + b • g) z 1 =
      a * spatialPlaneTrace f z 1 + b * spatialPlaneTrace g z 1 := by
  unfold spatialPlaneTrace
  rw [disk_hessian_sum a b hf hg]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private def sqSlot (q : ℂ →L[ℝ] ℝ) : ℂ → ℝ := fun z => q z * q z

private theorem slot_gradient (q : ℂ →L[ℝ] ℝ) :
    fderiv ℝ (sqSlot q) = fun z => q z • q + q z • q := by
  funext z
  unfold sqSlot
  rw [fderiv_fun_mul q.differentiableAt q.differentiableAt, q.hasFDerivAt.fderiv]

private theorem slot_trace (q : ℂ →L[ℝ] ℝ) (z : ℂ) :
    spatialPlaneTrace (sqSlot q) z 1 = 2 * (q 1 ^ 2 + q Complex.I ^ 2) := by
  have hd : DifferentiableAt ℝ (fun y => q y • q) z :=
    q.differentiableAt.smul_const q
  unfold spatialPlaneTrace
  rw [slot_gradient, fderiv_fun_add hd hd, fderiv_smul_const q.differentiableAt,
    q.hasFDerivAt.fderiv]
  simp only [add_apply, smulRight_apply, smul_apply, smul_eq_mul, mul_one]
  ring

private def bowl (A B L : ℝ) : ℂ → ℝ :=
  L • (reCLM : ℂ → ℝ) + (1 : ℝ) • (A • sqSlot imCLM + (-B) • sqSlot reCLM)

private theorem bowl_value (A B L : ℝ) (z : ℂ) :
    bowl A B L z = L * z.re + A * z.im ^ 2 - B * z.re ^ 2 := by
  simp [bowl, sqSlot, sq, sub_eq_add_neg, add_assoc]

private theorem bowl_smooth (A B L : ℝ) (z : ℂ) : ContDiffAt ℝ 2 (bowl A B L) z := by
  have ds (q : ℂ →L[ℝ] ℝ) : ContDiffAt ℝ 2 (sqSlot q) z :=
    q.contDiff.contDiffAt.mul q.contDiff.contDiffAt
  exact (reCLM.contDiff.contDiffAt.const_smul L).add
    ((((ds imCLM).const_smul A).add ((ds reCLM).const_smul (-B))).const_smul (1 : ℝ))

private theorem bowl_trace (A B L : ℝ) (z : ℂ) :
    spatialPlaneTrace (bowl A B L) z 1 = 2 * (A - B) := by
  have ds (q : ℂ →L[ℝ] ℝ) : ContDiffAt ℝ 2 (sqSlot q) z :=
    q.contDiff.contDiffAt.mul q.contDiff.contDiffAt
  have dr : spatialPlaneTrace reCLM z 1 = 0 := by
    unfold spatialPlaneTrace
    rw [show fderiv ℝ reCLM = fun _ => reCLM by funext y; exact reCLM.hasFDerivAt.fderiv]
    simp
  unfold bowl
  rw [trace_linear L 1 (g := A • sqSlot imCLM + (-B) • sqSlot reCLM) reCLM.contDiff.contDiffAt
    (((ds imCLM).const_smul A).add ((ds reCLM).const_smul (-B))),
    trace_linear A (-B) (ds imCLM) (ds reCLM), dr, slot_trace, slot_trace]
  simp
  ring

private theorem bowl_gradient (A B L : ℝ) : fderiv ℝ (bowl A B L) 0 1 = L := by
  have ds (q : ℂ →L[ℝ] ℝ) : DifferentiableAt ℝ (sqSlot q) 0 :=
    q.differentiableAt.mul q.differentiableAt
  have di := (ds imCLM).const_smul A
  have dr := (ds reCLM).const_smul (-B)
  unfold bowl
  rw [fderiv_add (reCLM.differentiableAt.const_smul L) ((di.add dr).const_smul (1 : ℝ)),
    fderiv_const_smul reCLM.differentiableAt, reCLM.hasFDerivAt.fderiv,
    fderiv_const_smul (di.add dr), fderiv_add di dr, fderiv_const_smul (ds imCLM),
    fderiv_const_smul (ds reCLM), slot_gradient, slot_gradient]
  simp


end MMPCheck.Projective
end
