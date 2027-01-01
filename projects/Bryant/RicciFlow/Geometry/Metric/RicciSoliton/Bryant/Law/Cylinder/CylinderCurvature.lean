/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/

import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.RoundHeat
import DifferentialGeometry.Geometry.Curvature.RoundCylinder
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Pullback

/-! # Curvature in the Lichnerowicz equation of the shrinking round cylinder

All formulas below permit any positive horizontal scale, so they apply at
every time strictly before the singular time. The curvature components
use the order `Rm(X,Y,Z,W) = ⟨W,R(X,Y)Z⟩`.
-/

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness
namespace BryantLaw
private local instance : Fact (Module.finrank ℝ LinkAmbient = 3 + 1) := ⟨by simp [LinkAmbient]⟩
local notation "g₃" => roundLinkMetric
local notation "P" => ModelWithCorners.prod (𝓡 3) 𝓘(ℝ)
local notation "Cyl" => RoundLink × ℝ

theorem ricci_shrinking_cylinder {a : ℝ} (ha : 0 < a) (x : Cyl) (u v : TangentSpace P x) :
    ricciTensor (cylinderMetric (scaleMetric a ha g₃)) x u v = 2 * (g₃).inner x.1 u.1 v.1 := by
  apply (ricciTensor_cylinderMetric (scaleMetric a ha g₃) x u v).trans
  apply (ricciTensor_scaleMetric a ha g₃ x.1 u.1 v.1).trans
  simpa only [Nat.cast_ofNat, show (3 : ℝ) - 1 = 2 by norm_num] using
    (ricciTensor_roundSphere (E := LinkAmbient) (n := 3) x.1 u.1 v.1)

theorem ricciSharp_shrinking_cylinder {a : ℝ} (ha : 0 < a) (x : Cyl) (v : TangentSpace P x) :
    ricciSharp (cylinderMetric (scaleMetric a ha g₃)) x v = ((2 / a) • v.1, (0 : ℝ)) := by
  apply DifferentialGeometry.Geometry.Connection.SmoothRiemannianMetric.eq_of_inner_eq
    (cylinderMetric (scaleMetric a ha g₃))
  intro w
  rw [inner_ricciSharp, ricci_shrinking_cylinder]
  rw [cylinderMetric_inner (scaleMetric a ha g₃) x
    (show TangentSpace P x from ((2 / a) • v.1, (0 : ℝ))) w]
  change 2 * (g₃).inner x.1 v.1 w.1 = a * (g₃).inner x.1 ((2 / a) • v.1) w.1 + 0 * w.2
  let V : TangentSpace (𝓡 3) x.1 := v.1
  let W : TangentSpace (𝓡 3) x.1 := w.1
  change 2 * (g₃).inner x.1 V W = a * (g₃).inner x.1 ((2 / a) • V) W + 0 * w.2
  rw [map_smul, smul_apply, smul_eq_mul]
  field_simp [ha.ne']
  ring

theorem riemann_shrinking_cylinder {a : ℝ} (ha : 0 < a) (x : Cyl) (u v w : TangentSpace P x) :
    riemannOp (LeviCivita (cylinderMetric (scaleMetric a ha g₃))) x u v w =
      ((g₃).inner x.1 v.1 w.1 • u.1 - (g₃).inner x.1 u.1 w.1 • v.1, (0 : ℝ)) := by
  rw [cylinderMetric, riemannOp_productMetric, riemannOp_scaleMetric]
  apply Prod.ext
  · exact round_riemann_one (E := LinkAmbient) (n := 3) x.1 u.1 v.1 w.1
  · exact riemannOp_line_eq_zero _ x.2 u.2 v.2 w.2

/-- In terms of the horizontally scaled metric, the sectional curvature of a
horizontal two-plane is exactly `1/a`; all axial components vanish. -/
theorem rm04_shrinking_cylinder {a : ℝ} (ha : 0 < a) (x : Cyl) (u v w z : TangentSpace P x) :
    metricRm04StandardAt (cylinderMetric (scaleMetric a ha g₃)) x u v w z =
      a⁻¹ * ((scaleMetric a ha g₃).inner x.1 v.1 w.1 * (scaleMetric a ha g₃).inner x.1 u.1 z.1 -
        (scaleMetric a ha g₃).inner x.1 u.1 w.1 * (scaleMetric a ha g₃).inner x.1 v.1 z.1) := by
  rw [metricRm04StandardAt_eq_inner_riemannOp, cylinderMetric_inner, riemann_shrinking_cylinder]
  let U : TangentSpace (𝓡 3) x.1 := u.1
  let V : TangentSpace (𝓡 3) x.1 := v.1
  let W : TangentSpace (𝓡 3) x.1 := w.1
  let Z : TangentSpace (𝓡 3) x.1 := z.1
  let G := (g₃).inner x.1
  change a * G Z (G V W • U - G U W • V) + z.2 * 0 =
    a⁻¹ * ((a * G V W) * (a * G U Z) - (a * G U W) * (a * G V Z))
  rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    show G Z U = G U Z from (g₃).symm _ _ _, show G Z V = G V Z from (g₃).symm _ _ _]
  field_simp [ha.ne']
  ring

end BryantLaw
