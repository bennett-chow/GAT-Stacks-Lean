import Continuation.DeterminantCurvature.Tensor.Exterior.ExteriorDerivative
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Analysis.Calculus.DifferentialForm.Basic

/-! Original manifold/model/simplex pullback slices. Source-only stage, not compiled. -/

noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.DifferentialForm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

/-- A smooth alternating coefficient field, regarded as a manifold form. -/
def ofContDiff (A : E → E [⋀^Fin k]→L[ℝ] ℝ) (hA : ContDiff ℝ ∞ A) :
    DifferentialForm 𝓘(ℝ,E) E k :=
  ⟨fun x => A x, by
    intro x
    apply (contMDiffAt_section (F := E [⋀^Fin k]→L[ℝ] ℝ)
      (E := Bundle.continuousAlternatingMap ℝ (Fin k) E (TangentSpace 𝓘(ℝ,E))
        ℝ (Bundle.Trivial E ℝ)) x).mpr
    convert hA.contMDiff x using 1
    funext y
    have h := continuousAlternatingMap_trivializationAt_apply
      (IM := 𝓘(ℝ,E)) (M := E) (m := k) (x₀ := x) (x := y)
      (L := (A y : TangentSpace 𝓘(ℝ,E) y [⋀^Fin k]→L[ℝ] ℝ))
    exact h.trans (by
      rw [TangentBundle.symmL_model_space]
      ext v
      rfl)⟩

@[simp] theorem ofContDiff_apply (A : E → E [⋀^Fin k]→L[ℝ] ℝ)
    (hA : ContDiff ℝ ∞ A) (x : E) : ofContDiff A hA x = A x := rfl

/-- Exterior differentiation agrees with the ordinary model-space derivative. -/
theorem exteriorDerivative_ofContDiff_apply (A : E → E [⋀^Fin k]→L[ℝ] ℝ)
    (hA : ContDiff ℝ ∞ A) (x : E) :
    exteriorDerivative (ofContDiff A hA) x = extDeriv A x := by
  have h := exteriorDerivative_localRepresentation (ofContDiff A hA)
    (x₀ := x) (x := x) (mem_extChartAt_source x)
    (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ,E)) (M := E) (x := x))
  simp only [continuousAlternatingMap_trivializationAt_apply,
    TangentBundle.symmL_model_space] at h
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
    Function.id_def, ofContDiff_apply, ContinuousLinearMap.one_def] at h
  have heq : (fun y => (A y).compContinuousLinearMap (ContinuousLinearMap.id ℝ E)) = A := by
    funext y
    ext v
    rfl
  apply ContinuousAlternatingMap.ext
  intro v
  exact congrArg (fun B => B v)
    (h.trans (congrArg (fun B => extDeriv B x) heq))


end DifferentialGeometry.DifferentialForm


