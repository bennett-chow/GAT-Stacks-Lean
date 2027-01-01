/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.Forcing
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.TestLaplacian
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Decay.Kato
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.JetAlgebra

/-! # Differentiation of the Bianchi identity for the angular forcing

The contracted identity for Law's drift defect holds as an equality of smooth
one-forms. Covariant derivatives commute with metric contractions, so the
gradient of the forcing is controlled by the second derivative of the actual
Lie strain and the derivative of the Lie bracket with the soliton gradient.
-/

noncomputable section
open Bundle Manifold
open scoped ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.PDE.DeTurck DifferentialGeometry.Integral.DivergenceTheorem
open BryantLaw

namespace BryantBlueprint
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {p : C^∞⟮I₄, M; ℝ⟯}
local notation "Vec" => Cₛ^∞⟮I₄; Euc 4, (TangentSpace I₄ : M → Type _)⟯
local notation "Field" => Tensor0SField (I := I₄) (M := M) ∞

/-- An equality of smooth one-forms for the complete defect of the rotation.
The transposition in the second trace gives the differential of the scalar trace. -/
theorem weightedVector_dual_eq_traces (hs : gradientRicciSoliton g p 0)
    (U B : Vec) (hB : ∀ x, B x = VectorField.mlieBracket I₄ U (gradG g p) x)
    (H : Field 2) (hH : ∀ x v w, H x (vec2 (I := I₄) v w) = lieDerivMetric g U x v w) :
    let D := metricNabla0S g H
    metricDualOneForm g (weightedVectorLaplacianSection g p U) =
      metricTraceFirstTwoField g D +
      (-(1/2 : ℝ)) • metricTraceFirstTwoField g (Tensor0SField.domDomCongr ∞
        (Equiv.swap (0 : Fin 3) 2) D) + metricDualOneForm g B := by
  let D := metricNabla0S g H
  let σ := Equiv.swap (0 : Fin 3) 2
  let P := Tensor0SField.domDomCongr ∞ σ D
  apply DFunLike.ext _ _ fun x => tensor0SSpace_ext (I := I₄) 1 x ?_
  intro vs
  have hv : vs = fun _ => vs 0 := funext fun i => congrArg vs (Subsingleton.elim i 0)
  rw [hv]
  let z := vs 0
  let F := metricTraceFirstTwoField g D
  let G := metricTraceFirstTwoField g P
  change metricDualOneForm g (weightedVectorLaplacianSection g p U) x (fun _ => z) =
    ((F x + (-(1/2 : ℝ)) • G x) + metricDualOneForm g B x) (fun _ => z)
  rw [Tensor0SSpace.add_apply, Tensor0SSpace.add_apply, Tensor0SSpace.smul_apply,
    smul_eq_mul, metricDualOneForm_apply, metricDualOneForm_apply,
    weightedVectorLaplacianSection_apply, hB]
  obtain ⟨e, he⟩ := BryantComparison.exists_frame g x finrank_euclideanSpace_fin
  have h := weightedVectorLaplacian_eq_div_strain_bracket hs U H hH x e he z
  rw [show F x (fun _ => z) = _ from traceField_frame g D x e he (fun _ => z),
    show G x (fun _ => z) = _ from traceField_frame g P x e he (fun _ => z)]
  apply h.trans
  congr 1
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h1 (i : Fin 4) : metricTraceInput (I := I₄) (e i) (e i) (fun _ : Fin 1 => z) =
      Fin.cons (e i) (vec2 (I := I₄) (e i) z) := by funext j; fin_cases j <;> rfl
  have h2 (i : Fin 4) : P x (metricTraceInput (I := I₄) (e i) (e i) (fun _ => z)) =
      D x (Fin.cons z (vec2 (I := I₄) (e i) (e i))) := by
    apply congrArg (D x)
    funext j
    fin_cases j <;> rfl
  simp_rw [h2, h1]
  ring

/-- Pointwise intrinsic control of the first derivative of Law's actual forcing
in four dimensions, in the metric and covariant derivative of the same soliton. -/
theorem weightedVector_derivative_le_strain_bracket (hs : gradientRicciSoliton g p 0)
    (U B : Vec) (hB : ∀ x, B x = VectorField.mlieBracket I₄ U (gradG g p) x)
    (H : Field 2) (hH : ∀ x v w, H x (vec2 (I := I₄) v w) = lieDerivMetric g U x v w)
    (x : M) :
    √(tensorSquare g (metricNabla0S g (metricDualOneForm g
      (weightedVectorLaplacianSection g p U))) x) ≤ 24 * covariantJetSize g H 2 x +
        √(tensorSquare g (metricNabla0S g (metricDualOneForm g B)) x) := by
  let D := metricNabla0S g H
  let σ := Equiv.swap (0 : Fin 3) 2
  let P := Tensor0SField.domDomCongr ∞ σ D
  let F := metricTraceFirstTwoField g D
  let G := metricTraceFirstTwoField g P
  change covariantJetSize g (metricDualOneForm g (weightedVectorLaplacianSection g p U)) 1 x ≤
    24 * covariantJetSize g H 2 x + covariantJetSize g (metricDualOneForm g B) 1 x
  rw [weightedVector_dual_eq_traces hs U B hB H hH]
  refine (covariantJetSize_add g (F + (-(1/2:ℝ)) • G) _ 1 x).trans
    (add_le_add ?_ le_rfl)
  apply (covariantJetSize_add g F _ 1 x).trans
  rw [covariantJetSize_smul]
  have hF := covariantJetSize_trace g D 1 x
  have hG := covariantJetSize_trace g P 1 x
  obtain ⟨e, he⟩ := BryantComparison.exists_frame g x finrank_euclideanSpace_fin
  have hP : covariantJetSize g P 1 x = covariantJetSize g D 1 x := congrArg Real.sqrt
    (normSq0S_iterCov_domDomCongr g σ D 1 x e (metricInverseInBasis_of_orthonormal g e he))
  have hD : covariantJetSize g D 1 x = covariantJetSize g H 2 x :=
    covariantJetSize_derivative g H 1 x
  change covariantJetSize g F 1 x ≤ √((4 : ℝ) ^ 4) * covariantJetSize g D 1 x at hF
  change covariantJetSize g G 1 x ≤ √((4 : ℝ) ^ 4) * covariantJetSize g P 1 x at hG
  rw [hP, hD] at hG
  rw [hD] at hF
  norm_num at hF hG ⊢
  linarith only [hF,hG]

end BryantBlueprint
