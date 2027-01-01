/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/

import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Blowdown.NormalClockLimit
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.PartitionOfUnity

/-! # Lie derivative in the normalized height clock

Moving the height at constant speed replaces the canonical generator by a
nonconstant multiple. Differentiating this multiple in both covariant slots
gives the finite-scale correction to Law's limiting equation.
-/

noncomputable section
open Set Filter Bundle Manifold
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.DivergenceTheorem
namespace BryantLaw
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [I.Boundaryless] [T2Space M]
local notation "Metric" => SmoothRiemannianMetric I M
local notation "Two" => Tensor0SField (I := I) (M := M) (n := ∞) 2
local notation "Vec" => ContMDiffSection I E ∞ (TangentSpace I : M → Type _)

/-- Covariant formula for the Lie derivative of a covariant two-tensor. -/
def tensorLieAlong (g : Metric) (A : Two) (X : Vec) (x : M) (u v : TangentSpace I x) : ℝ :=
  covStep g 2 A x (Fin.cons (X x) (vec2 (I := I) u v)) +
    A x (vec2 (I := I) ((LeviCivita g) X x u) v) +
    A x (vec2 (I := I) u ((LeviCivita g) X x v))

omit [I.Boundaryless] in
theorem tensorLieAlong_congr {g : Metric} {A : Two} {X Y : Vec} {x : M}
    (h : ∀ᶠ y in 𝓝 x, X y = Y y) (u v : TangentSpace I x) :
    tensorLieAlong g A X x u v = tensorLieAlong g A Y x u v := by
  have hc := (LeviCivita g).isCovariantDerivativeOnUniv.congr_of_eventuallyEq X.mdifferentiableAt
    (Y.mdifferentiableAt (x := x)) Filter.univ_mem h
  rw [tensorLieAlong, tensorLieAlong, hc, h.self_of_nhds]

omit [I.Boundaryless] in
/-- Leibniz rule for a scalar multiple of the Lie differentiation direction. -/
theorem tensorLieAlong_smul (g : Metric) (A : Two) (Y : Vec) (a : M → ℝ)
    (ha : ContMDiff I 𝓘(ℝ) ∞ a) (x : M) (u v : TangentSpace I x) :
    tensorLieAlong g A (smoothSmul a ha Y) x u v = a x * tensorLieAlong g A Y x u v +
      mvfderiv I a x u * A x (vec2 (I := I) (Y x) v) +
      mvfderiv I a x v * A x (vec2 (I := I) u (Y x)) := by
  have hd (w : TangentSpace I x) : LeviCivita g (smoothSmul a ha Y) x w =
      a x • (LeviCivita g Y x w) + mvfderiv I a x w • Y x :=
    congrArg (fun F : TangentSpace I x →L[ℝ] TangentSpace I x => F w)
      ((LeviCivita g).isCovariantDerivativeOnUniv.leibniz Y.mdifferentiableAt
        ((ha x).mdifferentiableAt (by simp)))
  simp only [tensorLieAlong, smoothSmul_apply, hd]
  rw [← tensor0S_curry_apply_cons, map_smul]
  change a x * (tensor0SCurry 2 x (covStep g 2 A x) (Y x) (vec2 (I := I) u v)) + _ + _ = _
  rw [tensor0S_curry_apply_cons, ← tensorLeftSlot_apply, map_add, map_smul, map_smul,
    ← tensorRightSlot_apply (A x) u (_ + _), map_add, map_smul, map_smul]
  simp only [smul_eq_mul, tensorLeftSlot_apply, tensorRightSlot_apply]
  ring

/-- In a smooth steady soliton the stability equation identifies the
Lichnerowicz operator with Lie differentiation by the potential gradient. -/
theorem steady_tensorLieAlong {g : Metric} {p : C^∞⟮I, M; ℝ⟯}
    (hs : gradientRicciSoliton g p 0) {A : Two} (hA : BryantBlueprint.SteadyStabilityEquation g p A)
    (x : M) (u v : TangentSpace I x) :
    tensorLieAlong g A (gradG g p) x u v = lichnerowiczValue g A x u v := by
  obtain ⟨e,he⟩ := Tensor0SBundle.exists_orthonormal_basis g x
  rw [lichnerowiczValue_eq_frame g A x e he]
  exact steady_lie_equals_lichnerowicz hs hA x e he u v

/-- The exact finite-scale corrected formula. Here `Y` is the generator of
the explicit chart clock, and `X` is the canonical soliton generator. Only the
germ of their relation is needed. -/
theorem tensorLieAlong_normalClock (g : Metric) (A : Two) (X Y : Vec) {r : ℝ} (hr : 0 < r)
    (x : M) (e u v : TangentSpace I x) (hpos : 1 - metricScalarAt g x / r ≠ 0)
    (hX : ∀ᶠ y in 𝓝 x, X y = (1 - metricScalarAt g y / r) • Y y)
    (hY : Y x = -Real.sqrt r • e)
    (hLie : tensorLieAlong g A X x u v = lichnerowiczValue g A x u v) :
    tensorLieAlong g A Y x u v = normalClockRhs g A r x e u v := by
  let a (y : M) := 1 - r⁻¹ * metricScalarAt g y
  have ha : ContMDiff I 𝓘(ℝ) ∞ a :=
    contMDiff_const.sub (contMDiff_const.mul (metricScalar_smooth g))
  have hXY : ∀ᶠ y in 𝓝 x, X y = smoothSmul a ha Y y := by
    filter_upwards [hX] with y hy
    simpa only [smoothSmul_apply, a, div_eq_inv_mul] using hy
  have had (w : TangentSpace I x) :
      mvfderiv I a x w = -(r⁻¹ * mvfderiv I (metricScalarAt g) x w) := by
    have hS := (metricScalar_smooth g x).mdifferentiableAt (by simp)
    change mvfderiv I ((fun _ : M => (1 : ℝ)) - fun y => r⁻¹ * metricScalarAt g y) x w = _
    have hprod : MDifferentiableAt I 𝓘(ℝ) (fun y => r⁻¹ * metricScalarAt g y) x :=
      mdifferentiableAt_const.mul hS
    rw [mvfderiv_sub (mdifferentiableAt_const (c := (1 : ℝ))) hprod,
      mvfderiv_const, sub_apply, zero_apply,
      mvfderiv_const_mul_apply _ w hS, zero_sub]
  rw [tensorLieAlong_congr hXY, tensorLieAlong_smul, had, had, hY] at hLie
  rw [← tensorLeftSlot_apply, map_smul, ← tensorRightSlot_apply (A x) u (_ • e), map_smul] at hLie
  simp only [tensorLeftSlot_apply, tensorRightSlot_apply, smul_eq_mul] at hLie
  have hsq : r⁻¹ * Real.sqrt r = (Real.sqrt r)⁻¹ := by
    field_simp [hr.ne', (Real.sqrt_pos.mpr hr).ne']
    nlinarith [Real.sq_sqrt hr.le]
  rw [normalClockRhs, eq_div_iff hpos]
  dsimp [a] at hLie
  rw [div_eq_inv_mul]
  linear_combination hLie +
    (mvfderiv I (metricScalarAt g) x u * A x (vec2 (I := I) e v) +
      mvfderiv I (metricScalarAt g) x v * A x (vec2 (I := I) u e)) * (-hsq)

end BryantLaw
