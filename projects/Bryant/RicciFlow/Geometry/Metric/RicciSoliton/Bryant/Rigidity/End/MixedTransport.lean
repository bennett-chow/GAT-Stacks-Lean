/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.LieDerivative.Cartan

/-! # The mixed strain in normal-flow coordinates

The calculation starts from the metric Lie derivative of the pinned differential-geometry
library. Its Cartan identity, metric compatibility and torsion freeness give a formula on
arbitrary vector fields. A product coordinate chart with zero radial-angular metric terms
then gives the exact mixed transport identity in the Bryant rigidity argument.
-/

noncomputable section
open Bundle Manifold Filter Topology Set
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.DeTurck DifferentialGeometry.PDE.RicciFlow.Pullback

namespace BryantBlueprint

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]

/-- The Lie derivative of the metric in the bracket formula, with the bracket convention
`[W,Y] = ∇_W Y − ∇_Y W`. The arguments need only be differentiable at the evaluation point. -/
theorem lieDerivMetric_eq_deriv_sub_brackets (g : SmoothRiemannianMetric I M)
    (W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {Y Z : ∀ x : M, TangentSpace I x} {x : M}
    (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    lieDerivMetric g W x (Y x) (Z x) =
      directionalDeriv (I := I) (fun p => g.inner p (Y p) (Z p)) x (W x) -
      g.inner x (VectorField.mlieBracket I W Y x) (Z x) -
      g.inner x (Y x) (VectorField.mlieBracket I W Z x) := by
  have hW : MDiffAt (T% (W : ∀ x, TangentSpace I x)) x :=
    W.contMDiff.mdifferentiable (by simp) x
  have hWY := (CovariantDerivative.torsion_eq_zero_iff _).mp (LeviCivita_torsion_eq_zero g) hW hY
  have hWZ := (CovariantDerivative.torsion_eq_zero_iff _).mp (LeviCivita_torsion_eq_zero g) hW hZ
  rw [cartan_formula_for_lie_deriv_metric, directionalDeriv_eq,
    (LeviCivita_isMetricCompatible g).apply hY hZ,
    ← hWY, ← hWZ]
  simp only [map_sub, sub_apply]
  ring

end Manifold

section Model

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private def modelConst (z : E) : ∀ x : E, TangentSpace 𝓘(ℝ, E) x := fun _ => z

omit [FiniteDimensional ℝ E] in
private theorem bracket_const_model (V : ∀ x : E, TangentSpace 𝓘(ℝ, E) x)
    (z x : E) : VectorField.mlieBracket 𝓘(ℝ, E) V (modelConst z) x =
      -fderiv ℝ V x z := by
  rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin]
  change VectorField.lieBracketWithin ℝ (V : E → E) (fun _ => z) univ x = _
  change (fderivWithin ℝ (fun _ : E => z) univ x) (V x) -
    (fderivWithin ℝ (V : E → E) univ x) z = _
  erw [fderivWithin_univ, fderivWithin_univ, fderiv_const_apply]
  change (0 : E) - _ = _
  rw [zero_sub]

omit [FiniteDimensional ℝ E] in
/-- A fixed Cartesian direction has bracket equal to the negative directional derivative. -/
theorem mlieBracket_const_model (V : ∀ x : E, TangentSpace 𝓘(ℝ, E) x) (z x : E) :
    VectorField.mlieBracket 𝓘(ℝ, E) V (fun _ => z) x = -fderiv ℝ V x z :=
  bracket_const_model V z x

/-- Coordinate formula in fixed vector-space directions and a varying metric. -/
theorem lieDerivMetric_model_apply (g : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (W : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : E → Type _)⟯)
    (x v w : E) :
    lieDerivMetric g W x v w =
      fderiv ℝ (fun p => g.inner p v w) x (W x) +
        g.inner x (fderiv ℝ (W : E → E) x v) w +
        g.inner x v (fderiv ℝ (W : E → E) x w) := by
  have hconst (z : E) : MDiffAt (T% (modelConst z)) x :=
    ((contMDiffAt_vectorSpace_iff_contDiffAt (V := modelConst z) (x := x)).mpr
      (contDiffAt_const (c := z) (n := ∞))).mdifferentiableAt (by simp)
  change lieDerivMetric g W x (modelConst v x) (modelConst w x) = _
  rw [lieDerivMetric_eq_deriv_sub_brackets g W (hconst v) (hconst w),
    bracket_const_model, bracket_const_model, directionalDeriv_eq, mfderiv_eq_fderiv]
  let B : E →L[ℝ] E →L[ℝ] ℝ := g.inner x
  let D := fderiv ℝ (W : E → E) x
  let t := fderiv ℝ (fun p => g.inner p v w) x (W x)
  change t - B (-(D v)) w - B v (-(D w)) = t + B (D v) w + B v (D w)
  simp

end Model

section Product

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

local notation "P" => ℝ × F
local notation "Iₚ" => 𝓘(ℝ, P)

/-- In local coordinates with orthogonal radial and angular directions, the mixed strain
is the angular metric applied to the angular part of the radial derivative, plus the
radial coefficient times the radial part of the angular derivative. -/
theorem lieDerivMetric_mixed_of_orthogonal
    (g : SmoothRiemannianMetric Iₚ P)
    (W : Cₛ^∞⟮Iₚ; P, (TangentSpace Iₚ : P → Type _)⟯) (x : P) (z : F)
    (horth : ∀ᶠ p in 𝓝 x, ∀ u : F, g.inner p (1, 0) (0, u) = 0) :
    lieDerivMetric g W x (1, 0) (0, z) =
      g.inner x (0, (fderiv ℝ (W : P → P) x (1, 0)).2) (0, z) +
        g.inner x (1, 0) (1, 0) * (fderiv ℝ (W : P → P) x (0, z)).1 := by
  let B (p : P) : P →L[ℝ] P →L[ℝ] ℝ := g.inner p
  let D := fderiv ℝ (W : P → P) x
  let radial : P := (1, 0)
  let ang (u : F) : P := (0, u)
  have hz : (fun p => B p radial (ang z)) =ᶠ[𝓝 x] (fun _ => 0) :=
    horth.mono (fun p hp => hp z)
  have hzero : fderiv ℝ (fun p => B p radial (ang z)) x = 0 :=
    hz.fderiv_eq.trans (fderiv_const_apply _)
  have hsplit (y : P) : y = y.1 • radial + ang y.2 := by ext <;> simp [radial, ang]
  have hradang (u : F) : B x radial (ang u) = 0 := horth.self_of_nhds u
  have h₁ (y : P) : B x y (ang z) = B x (ang y.2) (ang z) := by
    conv_lhs => rw [hsplit y]
    simp [hradang]
  have h₂ (y : P) : B x radial y = B x radial radial * y.1 := by
    conv_lhs => rw [hsplit y]
    simp [hradang, mul_comm]
  rw [lieDerivMetric_model_apply]
  change (fderiv ℝ (fun p => B p radial (ang z)) x) (W x) +
    B x (D radial) (ang z) + B x radial (D (ang z)) = _
  rw [hzero, h₁, h₂, show (0 : P →L[ℝ] ℝ) (W x) = 0 from rfl, zero_add]
  rfl

end Product

end BryantBlueprint
