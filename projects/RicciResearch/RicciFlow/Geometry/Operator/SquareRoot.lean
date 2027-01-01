/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity
import DifferentialGeometry.Geometry.Connection.LeviCivita.Defs
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The Laplacian of a positive square root

The chain rule is local at a positive value; no differentiability of the square
root at zero is used. This supplies the regularized-norm heat calculation.
-/

noncomputable section
open Filter Set Bundle DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology

namespace RicciFlow.Geometry.Operator

private theorem sqrt_second_derivative {z : ℝ} (hz : 0 < z) :
    HasDerivAt (deriv Real.sqrt) (-(4 * Real.sqrt z ^ 3)⁻¹) z := by
  have hs := Real.hasDerivAt_sqrt hz.ne'
  have hs0 : Real.sqrt z ≠ 0 := (Real.sqrt_pos.mpr hz).ne'
  have hd := ((hs.const_mul 2).inv (mul_ne_zero (by norm_num) hs0))
  have hd' : HasDerivAt (fun y => (2 * Real.sqrt y)⁻¹)
      (-(4 * Real.sqrt z ^ 3)⁻¹) z := by
    convert hd using 1
    field_simp
    ring
  apply hd'.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hz] with y hy
  exact (Real.hasDerivAt_sqrt hy.ne').deriv.trans (one_div _)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [T2Space M] in
/-- Pointwise square-root chain rule for the Levi-Civita Laplacian. -/
theorem laplacian_sqrt_of_pos (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {x : M} (hpos : 0 < f x) :
    laplacian (LeviCivita g) g (fun y => Real.sqrt (f y)) x =
      laplacian (LeviCivita g) g f x / (2 * Real.sqrt (f x)) -
      g.inner x (gradientFun g f x) (gradientFun g f x) / (4 * Real.sqrt (f x) ^ 3) := by
  have hphi : ∀ᶠ z in 𝓝 (f x), DifferentiableAt ℝ Real.sqrt z := by
    filter_upwards [lt_mem_nhds hpos] with z hz
    exact (Real.hasDerivAt_sqrt hz.ne').differentiableAt
  have h := laplacian_comp_of_eventually_differentiable (LeviCivita g) g hphi
    (sqrt_second_derivative hpos).differentiableAt
    (Eventually.of_forall (fun y => hf.mdifferentiableAt (by simp)))
    (gradientFun_mdiffAt g hf x)
  rw [(Real.hasDerivAt_sqrt hpos.ne').deriv, (sqrt_second_derivative hpos).deriv] at h
  convert h using 1
  ring

end RicciFlow.Geometry.Operator
