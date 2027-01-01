/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import ExceptionalIntersectionInputs

/-! # Zero exceptional intersection by logarithmic regularization -/

noncomputable section

open Set Filter MeasureTheory ComplexManifold DifferentialGeometry
open ComplexManifold.PotentialCurrent
open DifferentialGeometry.DifferentialForm (exteriorDerivative wedge)
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.MixedTrace
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    [T2Space G] [CompactSpace G]

private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩
local notation "I" => 𝓘(ℝ, E)
local notation "vol" => riemannianVolumeMeasure I G

open ComplexManifold.PotentialCurrent.PositivityStokes
open DifferentialGeometry.DifferentialForm (add_wedge wedge_comm differentialWedge pullback)
open DifferentialGeometry.PDE.RicciFlow
open Manifold
local notation "Sc" => C^∞⟮I, G; ℝ⟯

open DifferentialGeometry.Geometry.Operator
open private differential_scalar_comp from DifferentialGeometry.Geometry.Operator.HessianComposition
open DifferentialGeometry.DifferentialForm (differentialWedge_apply exteriorDerivative_fun_smul)

omit [T2Space G] [CompactSpace G] in
/-- A scalar derivative applied before taking the exterior derivative
gives the exact square term, including its coefficient. -/
theorem log_curvature (L : Sc) : LogCurvature L := by
  intro δ hd f hf Q D x w
  let P := fun s : ℝ => δ + Real.exp (1 - s)
  let a := fun s => δ / P s - 1
  have pos (s : ℝ) : 0 < P s := add_pos hd (Real.exp_pos _)
  have der (s : ℝ) : HasDerivAt P (-Real.exp (1 - s)) s := by
    simpa only [mul_neg_one] using
      (((hasDerivAt_id' s).const_sub 1).exp.const_add δ)
  have da (s : ℝ) : HasDerivAt (fun t => Real.log (P t)) (a s) s := by
    convert (der s).log (pos s).ne' using 1
    dsimp [a, P]
    field_simp [show δ + Real.exp (1 - s) ≠ 0 from (pos s).ne']
    ring
  have sm : ContDiff ℝ ∞ a := by
    have hp : ContDiff ℝ ∞ P := by unfold P; fun_prop
    exact (contDiff_const.div hp (fun s => (pos s).ne')).sub contDiff_const
  let A : Sc := ⟨a ∘ L, sm.contMDiff.comp L.contMDiff⟩
  have dc : A • manifoldDc J L L.contMDiff = manifoldDc J f f.contMDiff := by
    apply eq_manifoldDc_of_apply
    intro y v
    change a (L y) * manifoldDc J L L.contMDiff y ![v] = _
    rw [manifoldDc_apply_vec, show (⇑f) = fun z => Real.log (P (L z)) from funext hf,
      differential_scalar_comp («I» := I) y (da (L y)).differentiableAt
        (L.contMDiff.mdifferentiable (by simp) y) (J y v), (da (L y)).deriv]
    ring
  have dw : HasDerivAt a (w * (1 - w)) (L x) := by
    convert ((hasDerivAt_const (L x) δ).div (der (L x)) (pos _).ne').sub_const 1 using 1
    dsimp [w, P]
    field_simp [show δ + Real.exp (1 - L x) ≠ 0 from (pos _).ne']
    ring
  have ev (v : TangentSpace I x) :
      mvfderiv I A x v = w * (1 - w) * mvfderiv I L x v := by
    exact (differential_scalar_comp («I» := I) x dw.differentiableAt
      (L.contMDiff.mdifferentiable (by simp) x) v).trans (by rw [dw.deriv])
  have prod : differentialWedge A (manifoldDc J L L.contMDiff) x = (w * (1 - w)) • Q x := by
    ext v
    change differentialWedge A _ x v = w * (1 - w) * differentialWedge L _ x v
    rw [differentialWedge_apply, differentialWedge_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [ev]
    ring
  unfold manifoldDdc
  rw [← dc, exteriorDerivative_fun_smul]
  change D x + (differentialWedge A _ x + (w - 1) • D x) = _
  rw [prod, sub_smul, one_smul]
  abel

end MMPCheck.Projective
end
