import IndexTheory.Index.CurvatureProjectionFredholm
import IndexTheory.Index.CompactStabilizedKernelBundle
import Mathlib.Tactic.Linter

/-! The actual straight-line deformation of the two restricted curvature
operators, on the original closed derivative kernel with its inherited norm.
No fixed kernel dimension, orientation, or numerical index formula is assumed. -/
noncomputable section
set_option Elab.async false
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.RestrictedCurvatureHomotopy
open Set Topology Bundle
variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- On the literal tangent kernel, move from the affine curvature derivative
at zero to the full quadratic curvature derivative at one. -/
def family (G : P × E → F) (f1 f2 : P × E → Z) (x : P × E)
    (t : ℝ) : (fderiv ℝ G x).ker →L[ℝ] Z :=
  LevelSetFredholmCriticalValues.restrictedDerivative G f2 x +
    t • (LevelSetFredholmCriticalValues.restrictedDerivative G f1 x -
      LevelSetFredholmCriticalValues.restrictedDerivative G f2 x)

theorem family_zero (G : P × E → F) (f1 f2 : P × E → Z) (x : P × E) :
    family G f1 f2 x 0 = LevelSetFredholmCriticalValues.restrictedDerivative G f2 x := by
  simp only [family, zero_smul, add_zero]

theorem family_one (G : P × E → F) (f1 f2 : P × E → Z) (x : P × E) :
    family G f1 f2 x 1 = LevelSetFredholmCriticalValues.restrictedDerivative G f1 x := by
  simp only [family, one_smul]
  abel

theorem continuous_family (G : P × E → F) (f1 f2 : P × E → Z) (x : P × E) :
    Continuous (family G f1 f2 x) := by
  unfold family
  fun_prop

/-- Compactness is produced on the original tangent carrier by composing the
actual ambient compact correction with its actual closed-kernel inclusion. -/
theorem compact_restricted_correction (G : P × E → F) (f1 f2 : P × E → Z)
    (x : P × E) (hc : IsCompactOperator (fderiv ℝ f1 x - fderiv ℝ f2 x)) :
    IsCompactOperator (LevelSetFredholmCriticalValues.restrictedDerivative G f1 x -
      LevelSetFredholmCriticalValues.restrictedDerivative G f2 x) :=
  hc.comp_clm (fderiv ℝ G x).ker.subtypeL

/-- Every real parameter is Fredholm on the same literal domain, with the
same actual kernel-minus-cokernel index as the affine endpoint. -/
theorem fredholm_index [CompleteSpace (P × E)] [CompleteSpace Z]
    (G : P × E → F) (f1 f2 : P × E → Z) (x : P × E)
    (hbase : (LevelSetFredholmCriticalValues.restrictedDerivative G f2 x).IsFredholm)
    (hc : IsCompactOperator (fderiv ℝ f1 x - fderiv ℝ f2 x)) (t : ℝ) :
    (family G f1 f2 x t).IsFredholm ∧
      (family G f1 f2 x t).toLinearMap.index =
        (LevelSetFredholmCriticalValues.restrictedDerivative G f2 x).toLinearMap.index := by
  let : CompleteSpace (fderiv ℝ G x).ker :=
    (fderiv ℝ G x).isClosed_ker.completeSpace_coe
  have hk := (compact_restricted_correction G f1 f2 x hc).smul t
  exact ⟨isFredholm_add_compact _ _ hbase hk, index_add_compact _ _ hbase hk⟩

/-- One finite-dimensional subspace of the original target stabilizes the
entire interval. The resulting vector bundle is homeomorphic, over the
interval and by fiberwise actual CLEs, to the literal augmented-kernel subset. -/
theorem interval_kernel_bundle [CompleteSpace (P × E)] [CompleteSpace Z]
    (G : P × E → F) (f1 f2 : P × E → Z) (x : P × E)
    (hbase : (LevelSetFredholmCriticalValues.restrictedDerivative G f2 x).IsFredholm)
    (hc : IsCompactOperator (fderiv ℝ f1 x - fderiv ℝ f2 x)) :
    ∃ W : Submodule ℝ Z, FiniteDimensional ℝ W ∧
      ∃ n : ℕ, ∃ V : VectorBundleCore ℝ (Icc (0 : ℝ) 1) (Fin n → ℝ) (Icc (0 : ℝ) 1),
        ∃ e : V.TotalSpace ≃ₜ StabilizedKernelAtlas.ActualTotal
          (fun t : Icc (0 : ℝ) 1 =>
            CompactFredholmStabilization.augmented W (family G f1 f2 x t.val)),
        ∃ φ : ∀ t : Icc (0 : ℝ) 1, (Fin n → ℝ) ≃L[ℝ]
          (CompactFredholmStabilization.augmented W (family G f1 f2 x t.val)).ker,
          (∀ t v, (e ⟨t,v⟩).val.2 = (φ t v : (fderiv ℝ G x).ker × W)) ∧
          (∀ z, (e z).val.1 = z.1) ∧
          (∀ t : Icc (0 : ℝ) 1,
            (n : ℤ) = (family G f1 f2 x t.val).toLinearMap.index + Module.finrank ℝ W) := by
  let : CompleteSpace (fderiv ℝ G x).ker :=
    (fderiv ℝ G x).isClosed_ker.completeSpace_coe
  exact CompactStabilizedKernelBundle.exists_of_compact_family
    (fun t : Icc (0 : ℝ) 1 => family G f1 f2 x t.val)
    ((continuous_family G f1 f2 x).comp continuous_subtype_val)
    (fun t => (fredholm_index G f1 f2 x hbase hc t.val).1)
    (LevelSetFredholmCriticalValues.restrictedDerivative G f2 x).toLinearMap.index
    (fun t => (fredholm_index G f1 f2 x hbase hc t.val).2)

end IndexTheory.Index.RestrictedCurvatureHomotopy
#lint- only unusedArguments simpNF synTaut
