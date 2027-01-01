import DifferentialGeometry.Tensor.Exterior.Basic
import DifferentialGeometry.Bundle.TangentSpace
import Mathlib.Analysis.Calculus.DifferentialForm.Basic

/-! # Differential forms in a vector-space model

A smooth alternating coefficient field defines the actual bundled manifold
form. Its exterior derivative agrees with the ordinary Fréchet construction.
-/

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

namespace ContinuousAlternatingMap
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

/-- The radial primitive of a constant form differentiates to its degree times
that form. This is the algebraic normalization used for the unit-ball integral. -/
theorem extDeriv_curryLeft (A : E [⋀^Fin (k+1)]→L[ℝ] ℝ) (x : E) :
    extDeriv (fun y => A.curryLeft y) x = (k+1) • A := by
  rw [extDeriv, A.curryLeft.fderiv, alternatizeUncurryFin_curryLeft]

end ContinuousAlternatingMap

namespace DifferentialGeometry.DifferentialForm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

/-- A constant alternating form on its model vector space. -/
def constant (A : E [⋀^Fin k]→L[ℝ] ℝ) : DifferentialForm 𝓘(ℝ,E) E k :=
  ofContDiff (fun _ => A) contDiff_const

/-- Contraction of a constant form with the radial vector field. -/
def radial (A : E [⋀^Fin (k+1)]→L[ℝ] ℝ) : DifferentialForm 𝓘(ℝ,E) E k :=
  ofContDiff (fun x => A.curryLeft x) A.curryLeft.contDiff

@[simp] theorem constant_apply (A : E [⋀^Fin k]→L[ℝ] ℝ) (x : E) :
    constant A x = A := rfl

@[simp] theorem radial_apply (A : E [⋀^Fin (k+1)]→L[ℝ] ℝ) (x : E) :
    radial A x = A.curryLeft x := rfl

/-- The actual exterior derivative of the radial contraction. -/
theorem exteriorDerivative_radial (A : E [⋀^Fin (k+1)]→L[ℝ] ℝ) :
    exteriorDerivative (radial A) = (k+1 : ℝ) • constant A := by
  ext x v
  have h := exteriorDerivative_ofContDiff_apply (fun x => A.curryLeft x)
    A.curryLeft.contDiff x
  have ha := ContinuousAlternatingMap.extDeriv_curryLeft A x
  have hv := congrArg (fun B => B v)
    (h.trans (ha.trans (Nat.cast_smul_eq_nsmul (R := ℝ) (k+1) A).symm))
  change exteriorDerivative (radial A) x v = (k+1 : ℝ) * A v
  change exteriorDerivative (radial A) x v = ((k+1 : ℕ) : ℝ) * A v at hv
  simpa only [Nat.cast_add, Nat.cast_one] using hv

end DifferentialGeometry.DifferentialForm
