/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.RadialBracket
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.DeviationFactors
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.EndForcing
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.BracketDivergenceForm

/-! # Differentiating the exact radial drift bracket of a transported rotation -/

noncomputable section
open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.DeTurck DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
namespace BryantBlueprint.NormalEndChart
local notation "E₄" => Euc 4
local notation "I₄" => 𝓘(ℝ, E₄)
local notation "L∞" => comap (norm : E₄ → ℝ) atTop
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₄ M]
  [IsManifold I₄ ∞ M] [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
local notation "Vec" => Cₛ^∞⟮I₄; E₄, (TangentSpace I₄ : M → Type _)⟯

/-- The uncut bracket is a scalar multiple of the potential gradient with
coefficient `U(R)/(1-R)`, written without division. -/
theorem rotation_bracket_factor (C : NormalEndChart g f) (A : E₄ →L[ℝ] E₄) (U : Vec)
    (hU : ∀ x : E₄, C.start + 2 ≤ ‖x‖ → C.chartField U x = A x)
    (hA : ∀ x : E₄, ⟪x, A x⟫_ℝ = 0) {x : E₄} (hx : C.start + 2 < ‖x‖)
    (hR : C.chartScalar x < 1) :
    let y := C.chart x
    (1 - metricScalarAt g y) • lieBracketSection U (gradG g (-f)) y =
      g.inner y (gradFun g (metricScalarAt g) y) (U y) • gradFun g f y := by
  dsimp only
  have hsrc : x ∈ C.chart.source := (C.source_iff x).mpr (by linarith)
  have hpush := C.chartField_push U hsrc
  rw [hU x hx.le] at hpush
  change (1 - C.chartScalar x) • VectorField.mlieBracket I₄ U (gradG g (-f)) (C.chart x) = _
  rw [C.mlieBracket_rotation_grad_neg A U hU hx hR (hA x)]
  have hmap := (mfderiv I₄ I₄ C.chart x).map_smul (fderiv ℝ C.chartScalar x (A x))
    (radialDirection x)
  erw [hmap]
  rw [C.fderiv_chartScalar_apply hsrc, hpush, inner_gradFun]
  change (1 - C.chartScalar x) • (mvfderiv I₄ (metricScalarAt g) (C.chart x) (U (C.chart x)) •
    mfderiv I₄ I₄ C.chart x (‖x‖⁻¹ • x)) = _
  rw [C.normal x hsrc, smul_smul, smul_smul]
  congr 1
  let t := mvfderiv I₄ (metricScalarAt g) (C.chart x) (U (C.chart x))
  change (1 - C.chartScalar x) * t * (1 - C.chartScalar x)⁻¹ = t
  field_simp [sub_ne_zero.mpr (ne_of_gt hR)]

/-- The derivative of the numerator is the scalar curvature Hessian applied
to the rotation plus the contraction with the first derivative of the rotation. -/
theorem differential_rotation_scalar (U : Vec) (x : M) (v : TangentSpace I₄ x) :
    let R : C^∞⟮I₄, M; ℝ⟯ := ⟨metricScalarAt g, metricScalar_smooth g⟩
    mvfderiv I₄ (vectorPairing g (gradG g R) U) x v =
      iterCov g 0 (scalarCurvatureTensor g) 2 x (vec2 (I := I₄) v (U x)) +
        metricNabla0S g (metricDualOneForm g U) x (vec2 (I := I₄) v (gradG g R x)) := by
  let R : C^∞⟮I₄, M; ℝ⟯ := ⟨metricScalarAt g, metricScalar_smooth g⟩
  let G := gradG g R
  have H := (LeviCivita_isMetricCompatible g).mvfderiv_inner v
    (G.mdifferentiableAt (x := x)) U.mdifferentiableAt
  change mvfderiv I₄ (vectorPairing g G U) x v = _
  change mvfderiv I₄ (vectorPairing g G U) x v =
    metricNabla0S g (metricNabla0S g (scalarCurvatureTensor g)) x (vec2 (I := I₄) v (U x)) + _
  rw [metricNabla_scalarCurvatureTensor, metricNabla_metricDualOneForm,
    metricNabla_metricDualOneForm]
  exact H.trans (congrArg (_ + ·) (g.symm x _ _))

/-- Differentiating `(1-R)B = U(R)∇f` as a germ of smooth tangent fields
identifies all four numerical contributions to the covariant derivative of the bracket. -/
theorem rotation_bracket_derivative (hs : PositiveSolitonChart g f) (U B : Vec) {x : M}
    (hgerm : ∀ᶠ y in 𝓝 x, (1 - metricScalarAt g y) • B y =
      g.inner y (gradFun g (metricScalarAt g) y) (U y) • gradFun g f y)
    (v w : TangentSpace I₄ x) :
    let R := metricScalarAt g
    let G := gradFun g f x
    let T := gradFun g R x
    (1 - R x) * metricNabla0S g (metricDualOneForm g B) x (vec2 (I := I₄) v w) =
      g.inner x T v * g.inner x (B x) w +
      (iterCov g 0 (scalarCurvatureTensor g) 2 x (vec2 (I := I₄) v (U x)) +
        metricNabla0S g (metricDualOneForm g U) x (vec2 (I := I₄) v T)) * g.inner x G w +
      g.inner x T (U x) * ricciTensor g x v w := by
  let R : C^∞⟮I₄, M; ℝ⟯ := ⟨metricScalarAt g, metricScalar_smooth g⟩
  let a : C^∞⟮I₄, M; ℝ⟯ := 1 - R
  let b := vectorPairing g (gradG g R) U
  let G := gradG g f
  let deriv (Y : Vec) := (LeviCivita g) Y x v
  have hl (c : C^∞⟮I₄, M; ℝ⟯) (Y : Vec) :
      deriv (smoothSmul c c.contMDiff Y) = c x • deriv Y + mvfderiv I₄ c x v • Y x :=
    congrArg (fun L : TangentSpace I₄ x →L[ℝ] TangentSpace I₄ x => L v)
      ((LeviCivita g).isCovariantDerivativeOnUniv.leibniz Y.mdifferentiableAt
        (c.contMDiff.mdifferentiable (by simp) x))
  let L := smoothSmul a a.contMDiff B
  let S := smoothSmul b b.contMDiff G
  have hLS : ∀ᶠ y in 𝓝 x, L y = S y := hgerm
  have hc := (LeviCivita g).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    L.mdifferentiableAt S.mdifferentiableAt Filter.univ_mem hLS
  have hh : deriv L = deriv S :=
    congrArg (fun D : TangentSpace I₄ x →L[ℝ] TangentSpace I₄ x => D v) hc
  rw [show deriv L = _ from hl a B, show deriv S = _ from hl b G] at hh
  have H := congrArg (fun u : TangentSpace I₄ x => g.inner x u w) hh
  simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul] at H
  have ha : mvfderiv I₄ a x v = -g.inner x (gradFun g R x) v := by
    change mvfderiv I₄ ((fun _ : M => (1 : ℝ)) - (R : M → ℝ)) x v = _
    rw [mvfderiv_sub (mdifferentiableAt_const (c := (1 : ℝ)))
      (R.contMDiff.mdifferentiable (by simp) x), mvfderiv_const, sub_apply, zero_apply, zero_sub]
    exact congrArg Neg.neg (inner_gradFun g R x v).symm
  have hb := differential_rotation_scalar (g := g) U x v
  have hpot := hs.metricNabla_potentialDual x v w
  have hvw : Fin.cons v (fun _ : Fin 1 => w) = vec2 (I := I₄) v w := by
    funext i; fin_cases i <;> rfl
  rw [hvw, metricNabla_metricDualOneForm] at hpot
  rw [ha, show mvfderiv I₄ b x v = _ from hb, show g.inner x (deriv G) w = _ from hpot] at H
  dsimp only
  rw [metricNabla_metricDualOneForm]
  change (1 - R x) * g.inner x (deriv B) w = _
  let T := gradFun g (metricScalarAt g) x
  let n := iterCov g 0 (scalarCurvatureTensor g) 2 x (vec2 (I := I₄) v (U x)) +
    metricNabla0S g (metricDualOneForm g U) x (vec2 (I := I₄) v T)
  change (1 - R x) * g.inner x (deriv B) w + -g.inner x T v * g.inner x (B x) w =
    g.inner x T (U x) * ricciTensor g x v w + n * g.inner x (gradFun g f x) w at H
  change (1 - R x) * g.inner x (deriv B) w = g.inner x T v * g.inner x (B x) w +
    n * g.inner x (gradFun g f x) w + g.inner x T (U x) * ricciTensor g x v w
  linarith only [H]

end BryantBlueprint.NormalEndChart
