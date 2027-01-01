module
public import Continuation.DeterminantCurvature.Tensor.Exterior.DifferentialForm
public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth

/-! The original smooth form carriers with identical pointwise sections. -/
public section
noncomputable section
open Bundle
open scoped Manifold ContDiff
namespace DifferentialGeometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The section and submodule presentations of smooth forms are linearly equivalent
under the identity on the original alternating sections. -/
def differentialFormEquivSmoothForm (k : ℕ) :
    DifferentialForm I M k ≃ₗ[ℝ] TauCeti.SmoothForm I M ℝ k where
  toFun φ := ⟨φ, TauCeti.mem_smoothForms.mpr
    ((TauCeti.isSmoothBundleForm_def ∞ _).mpr φ.contMDiff)⟩
  invFun φ := ⟨φ.1, φ.contMDiff⟩
  left_inv φ := by ext x; rfl
  right_inv φ := by apply Subtype.ext; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The forward comparison preserves the entire underlying form. -/
@[simp]
theorem differentialFormEquivSmoothForm_apply (k : ℕ) (φ : DifferentialForm I M k) :
    (differentialFormEquivSmoothForm I M k φ).1 = φ := by rfl

/-- The inverse comparison preserves every pointwise alternating form. -/
@[simp]
theorem differentialFormEquivSmoothForm_symm_apply (k : ℕ)
    (φ : TauCeti.SmoothForm I M ℝ k) (x : M) :
    (differentialFormEquivSmoothForm I M k).symm φ x = φ.1 x := by rfl

end DifferentialGeometry
