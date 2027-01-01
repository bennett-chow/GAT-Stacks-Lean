/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of initial currents with coefficient tests.
-/
import RicciFlow.Analysis.Complex.ManifoldDc
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.JPullbackSmooth

/-! # Constant complementary forms in the complex model

In real coordinates on the model space, applying the complex structure
in every slot preserves constancy of the coefficient.
-/

noncomputable section

open Bundle Manifold Filter DifferentialGeometry ComplexManifold.PotentialCurrent
open DifferentialGeometry.DifferentialForm (exteriorDerivative exteriorDerivative_modelSpace)
open scoped Manifold ContDiff

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {m : ℕ}

/-- The smooth form with constant real alternating coefficient β. -/
def constant_test (β : E [⋀^Fin m]→L[ℝ] ℝ) : Form E E m := by
  let b : ∀ x : E, Bundle.continuousAlternatingMap ℝ (Fin m) E (TangentSpace 𝓘(ℝ, E)) ℝ
      (Bundle.Trivial E ℝ) x := fun _ => β
  refine ⟨b, ?_⟩
  intro x
  rw [contMDiffAt_section]
  refine (contMDiffAt_const (c := β)).congr_of_eventuallyEq ?_
  filter_upwards with y
  rw [continuousAlternatingMap_trivializationAt_apply, TangentBundle.symmL_model_space]
  ext v
  rfl

private theorem constant_test_d (α : Form E E m) {β : E [⋀^Fin m]→L[ℝ] ℝ}
    (h : ∀ x : E, (α x : E [⋀^Fin m]→L[ℝ] ℝ) = β) :
    exteriorDerivative α = 0 := by
  apply ContMDiffSection.ext
  intro x
  change (exteriorDerivative α x : E [⋀^Fin (m + 1)]→L[ℝ] ℝ) = 0
  rw [exteriorDerivative_modelSpace, funext h]
  ext v
  rw [extDeriv_apply (differentiableAt_const β)]
  simp
  rfl

/-- A form with constant coefficient and its J-pullback are both closed. -/
theorem constant_test_closed_of_eq (α : Form E E m) {β : E [⋀^Fin m]→L[ℝ] ℝ}
    (h : ∀ x : E, (α x : E [⋀^Fin m]→L[ℝ] ℝ) = β) :
    exteriorDerivative α = 0 ∧ exteriorDerivative (jPullback jPullbackSmooth α) = 0 := by
  refine ⟨constant_test_d α h, constant_test_d _ (β := β.compContinuousLinearMap (J₀ E)) ?_⟩
  intro x
  ext v
  change (α x : E [⋀^Fin m]→L[ℝ] ℝ) (fun i => J (E := E) (M := E) x (v i)) =
    β (fun i => J₀ E (v i))
  rw [h x]
  apply congrArg β
  funext i
  exact canonicalJ_isComplexI (E := E) (M := E) x (v i)

/-- Both derivatives vanish for the constant test of any degree. -/
theorem constant_test_closed (β : E [⋀^Fin m]→L[ℝ] ℝ) :
    exteriorDerivative (constant_test β) = 0 ∧
      exteriorDerivative (jPullback jPullbackSmooth (constant_test β)) = 0 :=
  constant_test_closed_of_eq (constant_test β) (β := β) (fun _ => rfl)

end MMPCheck
end
