/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundSeedWorldlineHeat
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.HeatHeightComparison
import RicciFlow.Analysis.Elliptic.LocalMaximum

/-! # The axial quadratic exhaustion of the full shrinking cylinder -/
noncomputable section
open Set Filter Topology Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology
namespace BryantBlueprint
private abbrev Cyl := (𝓡 3).prod 𝓘(ℝ, ℝ)

def roundHeatBarrier (x : RoundCylinder) : ℝ := 1 + x.2 * x.2

theorem roundHeatBarrier_smooth : ContMDiff Cyl 𝓘(ℝ, ℝ) ∞ roundHeatBarrier :=
  contMDiff_const.add (contMDiff_snd.mul contMDiff_snd)

theorem roundHeatBarrier_proper (R : ℝ) : IsCompact {x | roundHeatBarrier x ≤ R} := by
  have hclosed : IsClosed {x | roundHeatBarrier x ≤ R} :=
    isClosed_le roundHeatBarrier_smooth.continuous continuous_const
  apply (isCompact_univ.prod (isCompact_Icc (a := -(|R| + 1)) (b := |R| + 1))).of_isClosed_subset
    hclosed
  intro x hx
  change 1 + x.2 * x.2 ≤ R at hx
  refine ⟨mem_univ _, ?_, ?_⟩ <;>
    nlinarith only [hx, le_abs_self R, abs_nonneg R, sq_nonneg (x.2 - 1), sq_nonneg (x.2 + 1)]

/-- The axial height has parallel unit gradient in each time slice, so the
quadratic exhaustion has Laplacian exactly two. -/
theorem cylinderHeatOperator_barrier {r : ℝ} (hr : r < 0) (x : RoundCylinder) :
    cylinderHeatOperator r roundHeatBarrier x = 2 := by
  let t : Iio (0 : ℝ) := ⟨r, hr⟩
  let g := scaleMetric (-4 * r) (by linarith : 0 < -4 * r) BryantLaw.roundLinkMetric
  let G := cylinderMetric g
  let z : RoundCylinder → ℝ := Prod.snd
  have hz : ContMDiff Cyl 𝓘(ℝ, ℝ) ∞ z := contMDiff_snd
  have hzz := hz.mul hz
  have hgrad : gradientFun G z = cylinderAxis :=
    funext (gradFun_height_eq_cylinderAxis g)
  have htrace : laplacian (LeviCivita G) G z x = 0 := by
    unfold laplacian divergence
    rw [hgrad]
    have he : (LeviCivita G) cylinderAxis x = 0 := by
      ext v
      exact leviCivita_cylinderAxis g x v
    rw [he]
    simp
  unfold cylinderHeatOperator
  rw [dite_eq_left hr]
  change laplacian (LeviCivita G) G (fun p => 1 + (z * z) p) x = 2
  rw [laplacian_add_const (LeviCivita G) G 1 (Eventually.of_forall
      (hzz.mdifferentiable (by simp)))
    ((gradientFun_contMDiffAt G (hzz x)).mdifferentiableAt (by simp))]
  change laplacian (LeviCivita G) G (fun p => z p * z p) x = 2
  rw [laplacian_mul_at (LeviCivita G) G (Eventually.of_forall (hz.mdifferentiable (by simp)))
      (Eventually.of_forall (hz.mdifferentiable (by simp)))
      ((gradientFun_contMDiffAt G (hz x)).mdifferentiableAt (by simp))
      ((gradientFun_contMDiffAt G (hz x)).mdifferentiableAt (by simp)),
    htrace, hgrad, cylinderMetric_axis_unit]
  ring

end BryantBlueprint
