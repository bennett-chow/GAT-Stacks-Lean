/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OrbifoldHeatSupersolution
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SteadyHeatPhase

/-! # The corrected Gaussian phase on all orbifold uniformizers -/
noncomputable section
open Set Filter Manifold Topology
open scoped Manifold Topology ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open BryantBlueprint BryantBlueprint.SphericalEnd
namespace BryantOrbifold
variable {X : Type*} [MetricSpace X] {A : Atlas X} {g : RiemannianMetric A} {f : SmoothFunction A}

private def liftedScalar (g : RiemannianMetric A) (p : X) :
    C^∞⟮model,(A.chart p).Domain; ℝ⟯ := ⟨metricScalarAt (g.lift p),metricScalar_smooth _⟩

private theorem liftedScalar_nonneg (H : CylindricalModel g f) (p : X) (z : (A.chart p).Domain) :
    0 ≤ liftedScalar g p z := by
  change 0 ≤ metricScalarAt (g.lift p) z
  rw [← g.scalar_project]
  exact H.scalar_nonneg _

/-- The Gaussian cosine phase corrected by the time integral of the
scalar reaction barrier, with the constant 1 added to allow compact minorants. -/
def correctedPhase (H : CylindricalModel g f) (E a ξ r : ℝ) : SmoothFunction A where
  value x := 1 + Real.exp (-(a^2)*E*r) * Real.cos (a*f x+(ξ+a*E*r)) +
    a^2 * (2*Real.log (1 + max r 0 / 2 * g.scalar x))
  smooth_lift p := by
    let W := scalarHeatCorrection (liftedScalar g p) (liftedScalar_nonneg H p) r
    have h := ((ContMDiffMap.const (1:ℝ) + steadyHeatPhase (f.lift p) E a ξ r) + a^2 • W).contMDiff
    convert h using 1
    ext z
    change 1 + _ * _ + a^2 * (2*Real.log (1 + max r 0 / 2 * g.scalar ((A.chart p).project z))) = _
    rw [g.scalar_project]
    rfl

/-- Time derivative of the corrected phase at positive elapsed time. -/
def phaseTimeDerivative (g : RiemannianMetric A) (f : SmoothFunction A) (E a ξ r : ℝ) (x : X) :=
  Real.exp (-(a^2)*E*r) * (-(a*E)*Real.sin (a*f x+(ξ+a*E*r)) -
    a^2*E*Real.cos (a*f x+(ξ+a*E*r))) + a^2 * (g.scalar x / (1+r/2*g.scalar x))

theorem hasDerivAt_correctedPhase (H : CylindricalModel g f) (E a ξ : ℝ) {r : ℝ} (hr : 0 < r)
    (x : X) : HasDerivAt (fun t => correctedPhase H E a ξ t x)
      (phaseTimeDerivative g f E a ξ r x) r := by
  let z := (A.chart x).origin
  have hp := hasDerivAt_steadyHeatPhase (f.lift x) E a ξ r z
  have hw := hasDerivAt_scalarHeatCorrection (liftedScalar g x) (liftedScalar_nonneg H x) hr z
  have h := (hp.const_add 1).add (hw.const_mul (a^2))
  change HasDerivAt (fun t => 1 + Real.exp (-(a^2)*E*t) * Real.cos (a*(f.lift x z)+(ξ+a*E*t)) +
    a^2 * (2*Real.log (1 + max t 0 / 2 * g.scalar x)))
    (Real.exp (-(a^2)*E*r) * (-(a*E)*Real.sin (a*(f.lift x z)+(ξ+a*E*r)) -
      a^2*E*Real.cos (a*(f.lift x z)+(ξ+a*E*r))) + a^2 * (g.scalar x / (1+r/2*g.scalar x))) r at h
  simpa only [SmoothFunction.lift_apply,z,A.center,correctedPhase,phaseTimeDerivative] using h

theorem correctedPhase_nonneg (H : CylindricalModel g f) {E : ℝ} (hE : 0 ≤ E) (a ξ : ℝ)
    {r : ℝ} (hr : 0 ≤ r) (x : X) : 0 ≤ correctedPhase H E a ξ r x := by
  have hD : Real.exp (-(a^2)*E*r) ≤ 1 := Real.exp_le_one_iff.mpr
    (by nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg a) hE) hr])
  have hP := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (a*f x+(ξ+a*E*r)))
    (Real.exp_pos (-(a^2)*E*r)).le
  have hW := Real.log_nonneg (le_add_of_nonneg_right
    (mul_nonneg (show 0 ≤ max r 0 / 2 by positivity) (H.scalar_nonneg x)))
  change 0 ≤ 1 + _ * _ + a^2 * (2*Real.log _)
  linarith only [hD,hP,mul_nonneg (sq_nonneg a) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hW)]

/-- On every covering chart the scalar correction absorbs the complete
curvature defect of the transported phase. -/
theorem driftedHeatOperator_correctedPhase_le (H : CylindricalModel g f) {E : ℝ}
    (hE : ∀ x, g.scalar x + g.energy f x = E) (a ξ : ℝ) {r : ℝ} (hr : 0 ≤ r) (x : X) :
    driftedHeatOperator g f (correctedPhase H E a ξ r) x ≤ phaseTimeDerivative g f E a ξ r x := by
  let R := liftedScalar g x
  let z := (A.chart x).origin
  let W := scalarHeatCorrection R (liftedScalar_nonneg H x) r
  let P := steadyHeatPhase (f.lift x) E a ξ r
  let V : C^∞⟮model,(A.chart x).Domain; ℝ⟯ := ContMDiffMap.const 1 + P + a^2 • W
  have hlift : (correctedPhase H E a ξ r).lift x = V := by
    ext u
    change 1 + _ * _ + a^2 * (2*Real.log (1 + max r 0 / 2 * g.scalar ((A.chart x).project u))) = _
    rw [g.scalar_project]
    rfl
  have hE' (u : (A.chart x).Domain) : hamiltonEnergy (g.lift x) (f.lift x) u = E := by
    have h := hE ((A.chart x).project u)
    simpa only [hamiltonEnergy,g.scalar_project,g.energy_project] using h
  have hR (u : (A.chart x).Domain) :
      weightedLaplacian (g.lift x) (-(f.lift x)) R u ≤ -(R u)^2/2 := by
    have h := gradientRicciSoliton_weightedLaplacian_scalar (H.steady x) u
    change weightedLaplacian (g.lift x) (-(f.lift x)) R u = _ at h
    have hh := BryantComparison.trace_sq_div_four_le_ricci_norm (g.lift x) u
    change R u ^2 / 4 ≤ _ at hh
    linarith
  have hE0 : 0 ≤ E := by
    rw [← hE' z]
    exact add_nonneg (liftedScalar_nonneg H x z) (metric_inner_self_nonneg (g.lift x) z _)
  have hD : Real.exp (-(a^2)*E*r) ≤ 1 := Real.exp_le_one_iff.mpr
    (by nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg a) hE0) hr])
  have hP : P z ≤ 1 := (mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_le_one _)).trans hD
  have hW := weighted_scalarHeatCorrection_add_le (g.lift x) (f.lift x) R
    (liftedScalar_nonneg H x) hR hr z
  change weightedLaplacian (g.lift x) (-(f.lift x)) W z + R z ≤ _ at hW
  apply (steadyHeatOperator_eq_weighted (g.lift x) (f.lift x)
    ((correctedPhase H E a ξ r).lift x) z).le.trans
  rw [hlift]
  dsimp only [V]
  rw [weightedLaplacian_add,weightedLaplacian_add,
    weightedLaplacian_const,zero_add,weightedLaplacian_const_smul]
  have he := weighted_steadyHeatPhase (g.lift x) (f.lift x) hE' (H.steady x) a ξ r z
  change weightedLaplacian (g.lift x) (-(f.lift x)) P z = _ at he
  rw [he]
  have hpc := mul_le_mul_of_nonneg_left hP (mul_nonneg (sq_nonneg a) (liftedScalar_nonneg H x z))
  dsimp only [phaseTimeDerivative]
  have hf : f.lift x z = f x := by simp only [SmoothFunction.lift_apply,z,A.center]
  rw [hf]
  change _ ≤ Real.exp _ * (-(a*E)*Real.sin (a*f x+(ξ+a*E*r)) -
    a^2*E*Real.cos (a*f x+(ξ+a*E*r))) + a^2*(R z/(1+r/2*R z))
  dsimp only [P,steadyHeatPhase_apply] at hpc
  rw [hf] at hpc
  change _ * (-(a*E)*Real.sin _ - a^2*(E-R z)*Real.cos _) + _ ≤ _
  linarith only [hpc,mul_le_mul_of_nonneg_left hW (sq_nonneg a)]

end BryantOrbifold
