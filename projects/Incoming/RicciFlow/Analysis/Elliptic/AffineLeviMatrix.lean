/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.RegularMassChart
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Module

/-! # The Levi matrix of a mixture in a fixed background -/

open Filter
open scoped Topology ContDiff

namespace Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ}

/-- The inner partial derivative exists for all nearby parallel slices. -/
theorem differentiable_axis_slices (hf : ContDiffAt ℝ ∞ f 0) (a b : E) :
    ∀ᶠ r : ℝ in 𝓝 0, DifferentiableAt ℝ (fun t : ℝ => f (r • a + t • b)) 0 := by
  have line : Tendsto (fun r : ℝ => r • a) (𝓝 0) (𝓝 0) := by
    have c : Continuous (fun r : ℝ => r • a) := by fun_prop
    simpa only [zero_smul] using c.tendsto (0 : ℝ)
  filter_upwards [line.eventually ((hf.of_le (m := 1) (by simp)).eventually (by simp))]
    with r hr
  have at0 : DifferentiableAt ℝ f (r • a + (0 : ℝ) • b) := by
    simpa using hr.differentiableAt_one
  exact at0.comp 0 (show DifferentiableAt ℝ (fun t : ℝ => r • a + t • b) 0 by fun_prop)

/-- The outer derivative exists because the inner one is evaluation
of the differential on b along the first axis. -/
theorem differentiable_axis_field (hf : ContDiffAt ℝ ∞ f 0) (a b : E) :
    DifferentiableAt ℝ (fun r : ℝ => deriv (fun t : ℝ => f (r • a + t • b)) 0) 0 := by
  have line : Tendsto (fun r : ℝ => r • a) (𝓝 0) (𝓝 0) := by
    have c : Continuous (fun r : ℝ => r • a) := by fun_prop
    simpa only [zero_smul] using c.tendsto (0 : ℝ)
  have field : DifferentiableAt ℝ (fun x => fderiv ℝ f x b) ((0 : ℝ) • a) := by
    rw [zero_smul]
    exact ((hf.fderiv_right (m := 1) (by simp)).clm_apply contDiffAt_const).differentiableAt_one
  have d : DifferentiableAt ℝ (fun r : ℝ => r • a) 0 := by fun_prop
  apply (field.comp 0 d).congr_of_eventuallyEq
  filter_upwards [line.eventually ((hf.of_le (m := 1) (by simp)).eventually (by simp))]
    with r hr
  have move : HasDerivAt (fun t : ℝ => r • a + t • b) b 0 := by
    simpa only [zero_add, one_smul, one_mul] using!
      (hasDerivAt_const (0 : ℝ) (r • a)).add ((hasDerivAt_id' (0 : ℝ)).smul_const b)
  exact (hr.differentiableAt_one.hasFDerivAt.comp_hasDerivAt_of_eq 0 move
    (by simp)).deriv

/-- Add and scale at both derivative stages. Totalized derivatives
alone would not justify either addition rule. -/
theorem axisDerivative_mix (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0)
    (s t : ℝ) (a b : E) :
    axisDerivative (fun x => s * f x + t * g x) a b =
      s * axisDerivative f a b + t * axisDerivative g a b := by
  let D := fun (u : E → ℝ) (r : ℝ) => deriv (fun z : ℝ => u (r • a + z • b)) 0
  have e : D (fun x => s * f x + t * g x) =ᶠ[𝓝 0] fun r => s * D f r + t * D g r := by
    filter_upwards [differentiable_axis_slices hf a b, differentiable_axis_slices hg a b]
      with r df dg
    exact ((df.hasDerivAt.const_mul s).add (dg.hasDerivAt.const_mul t)).deriv
  refine e.deriv_eq.trans ?_
  exact (((differentiable_axis_field hf a b).hasDerivAt.const_mul s).add
    ((differentiable_axis_field hg a b).hasDerivAt.const_mul t)).deriv

/-- Both orders of differentiation have the same linearity. -/
theorem axisHessian_mix (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0)
    (s t : ℝ) (a b : E) :
    axisHessian (fun x => s * f x + t * g x) a b =
      s * axisHessian f a b + t * axisHessian g a b := by
  simp only [axisHessian, axisDerivative_mix hf hg]
  ring

/-- All entries, including imaginary off-diagonal entries, obey
the same combination rule. -/
theorem chartLevi_mix {ι : Type*} (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0)
    (s t : ℝ) (a b : ι → E) :
    chartLevi (fun x => s * f x + t * g x) a b =
      s • chartLevi f a b + t • chartLevi g a b := by
  ext i j : 1
  simp only [chartLevi, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
    axisHessian_mix hf hg, Complex.real_smul]
  push_cast
  ring

end Real

namespace MeasureTheory.RegularMassChart

/-- The background occurs once because the two weights sum to one. -/
theorem spatialMatrix_mix {X Y : Type*} {n : ℕ} (C : RegularMassChart X Y n)
    {u v : X → ℝ} (x : X)
    (hu : ContDiffAt ℝ ∞ (u ∘ C.chart x) 0) (hv : ContDiffAt ℝ ∞ (v ∘ C.chart x) 0)
    {s t : ℝ} (st : s + t = 1) :
    C.spatialMatrix (fun y => s * u y + t * v y) x =
      s • C.spatialMatrix u x + t • C.spatialMatrix v x := by
  unfold spatialMatrix
  change C.background x + Real.chartLevi
    (fun z => s * (u ∘ C.chart x) z + t * (v ∘ C.chart x) z) _ _ = _
  rw [Real.chartLevi_mix hu hv]
  have e := congrArg (fun a : ℝ => a • C.background x) st
  simp only [add_smul, one_smul] at e
  rw [smul_add, smul_add, add_add_add_comm (s • C.background x), e]

end MeasureTheory.RegularMassChart
