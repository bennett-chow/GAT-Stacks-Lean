import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Complex
import Mathlib.LinearAlgebra.Orientation
import Mathlib.Tactic.Linter

/-! Actual finite-dimensional complex orientations, including rank zero.
These are reference orientations only; no orientation of a real Fredholm
family or of the SW quotient is assumed or concluded. -/
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.ComplexReferenceOrientation
open Module
variable {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E]
  [IsScalarTower ℝ ℂ E]

/-- The real determinant of a complex-linear endomorphism is its complex
determinant's squared norm, on the same underlying module. -/
theorem det_realification (f : E →ₗ[ℂ] E) :
    (f.restrictScalars ℝ).det = Complex.normSq f.det := by
  rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply]

/-- Every actual complex-linear automorphism preserves real orientation. -/
theorem det_realification_pos (e : E ≃ₗ[ℂ] E) :
    0 < (e.toLinearMap.restrictScalars ℝ).det := by
  rw [det_realification]
  exact Complex.normSq_pos.mpr e.isUnit_det'.ne_zero

variable {ι : Type*}

/-- Interleave each complex basis vector with its multiple by i. -/
def realBasis (b : Basis ι ℂ E) : Basis (ι × Fin 2) ℝ E :=
  Complex.basisOneI.smulTower' b

theorem realBasis_map {F : Type*} [AddCommGroup F] [Module ℂ F] [Module ℝ F]
    [IsScalarTower ℝ ℂ F] (b : Basis ι ℂ E) (e : E ≃ₗ[ℂ] F) :
    realBasis (b.map e) = (realBasis b).map (e.restrictScalars ℝ) := by
  ext ij
  simp [realBasis, Basis.smulTower'_apply]

variable [Fintype ι] [DecidableEq ι]

/-- The real orientation determined by a complex basis is independent of
that basis, using its actual complex change-of-basis automorphism. -/
theorem orientation_independent (b c : Basis ι ℂ E) :
    (realBasis b).orientation = (realBasis c).orientation := by
  let e := b.equiv c (Equiv.refl ι)
  have he : b.map e = c := by
    ext i
    simp [e]
  rw [← he, realBasis_map]
  exact ((realBasis b).orientation_comp_linearEquiv_eq_iff_det_pos (e.restrictScalars ℝ)).mpr
    (det_realification_pos e) |>.symm

/-- A concrete reference orientation of the original complex vector space. -/
def orientation [FiniteDimensional ℂ E] : Orientation ℝ E (Fin (finrank ℂ E) × Fin 2) :=
  (realBasis (finBasis ℂ E)).orientation

/-- The concrete reference agrees with every complex basis of the same
standard index type. The comparison includes zero-dimensional kernels. -/
theorem orientation_eq [FiniteDimensional ℂ E]
    (b : Basis (Fin (finrank ℂ E)) ℂ E) :
    orientation (E := E) = (realBasis b).orientation :=
  orientation_independent (finBasis ℂ E) b

/-- Every genuine complex change of kernel coordinates preserves the
constructed real reference orientation. -/
theorem orientation_preserved [FiniteDimensional ℂ E] (e : E ≃ₗ[ℂ] E) :
    Orientation.map (Fin (finrank ℂ E) × Fin 2) (e.restrictScalars ℝ)
      (orientation (E := E)) = orientation (E := E) := by
  unfold orientation
  rw [← Basis.orientation_map, ← realBasis_map]
  exact (orientation_independent (finBasis ℂ E) ((finBasis ℂ E).map e)).symm

/-- Naturality under an actual complex-linear equivalence between different
spaces, with the basis and its index carried through the same map. -/
theorem basis_orientation_natural {F : Type*} [AddCommGroup F] [Module ℂ F]
    [Module ℝ F] [IsScalarTower ℝ ℂ F] (b : Basis ι ℂ E) (e : E ≃ₗ[ℂ] F) :
    (realBasis (b.map e)).orientation =
      Orientation.map (ι × Fin 2) (e.restrictScalars ℝ) (realBasis b).orientation := by
  rw [realBasis_map, Basis.orientation_map]

end IndexTheory.Index.ComplexReferenceOrientation
#lint- only unusedArguments simpNF synTaut
