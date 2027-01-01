module

public import TauCeti.Geometry.Manifold.DeRham.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
public import Mathlib.LinearAlgebra.Isomorphisms

/-! The actual oriented integral descends to the established de Rham cohomology. -/
public section
noncomputable section
open Set
open scoped Manifold ContDiff
namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] {k : ℕ}

section SmoothIntegral
variable [IsManifold I 1 M]

/-- On a compact manifold, the established oriented top-form integral is a linear map
on all smooth forms of the orientation degree, including degree zero. -/
def SmoothForm.integralₗ (o : Manifold.Orientation I M (Fin k)) :
    SmoothForm I M ℝ k →ₗ[ℝ] ℝ where
  toFun φ := integralTopForm o φ.1
  map_add' φ ψ := by
    rw [SmoothForm.add_toRoughForm]
    let b := Module.finBasisOfFinrankEq ℝ E (by simpa using o.card_eq.symm)
    exact integralTopForm_add_of_integrable o
      (φ.isSmoothForm.integrableTopForm (isClosed_tsupport _).isCompact b)
      (ψ.isSmoothForm.integrableTopForm (isClosed_tsupport _).isCompact b)
  map_smul' c φ := by
    rw [SmoothForm.smul_toRoughForm, integralTopForm_smul]
    rfl

/-- The linear integral is the existing actual top-form integral. -/
@[simp]
theorem SmoothForm.integralₗ_apply (o : Manifold.Orientation I M (Fin k))
    (φ : SmoothForm I M ℝ k) : SmoothForm.integralₗ o φ = integralTopForm o φ.1 := by
  rfl

/-- Reversing the orientation negates the integral linear map on smooth forms. -/
@[simp]
theorem SmoothForm.integralₗ_neg_orientation (o : Manifold.Orientation I M (Fin k)) :
    SmoothForm.integralₗ (-o) = -SmoothForm.integralₗ o := by
  ext φ
  exact integralTopForm_neg o φ.1

end SmoothIntegral

section Cohomology
variable [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]

/-- An exact smooth top form has zero integral. The degree-zero case uses the actual
zero exact-form submodule; positive degrees use Stokes on the supplied primitive. -/
theorem integralTopForm_eq_zero_of_mem_exactForms
    (o : Manifold.Orientation I M (Fin k)) {φ : SmoothForm I M ℝ k}
    (hφ : φ ∈ exactForms I M k) : integralTopForm o φ.1 = 0 := by
  cases k with
  | zero =>
    rw [exactForms_zero, Submodule.mem_bot] at hφ
    subst φ
    exact integralTopForm_zero o
  | succ k =>
    rw [exactForms_succ, LinearMap.mem_range] at hφ
    obtain ⟨ψ, rfl⟩ := hφ
    rw [mextDerivₗ_apply]
    apply integralTopForm_mextDeriv_eq_zero o
    · exact (isSmoothForm_def 1 ψ.1).mpr (ψ.contMDiff.of_le (by simp))
    · exact (isClosed_tsupport _).isCompact

private theorem ker_class_le_ker_integral (o : Manifold.Orientation I M (Fin k)) :
    LinearMap.ker (deRhamCohomology.mk I (M := M) k) ≤
      LinearMap.ker ((SmoothForm.integralₗ o).comp (closedForms I M k).subtype) := by
  intro φ hφ
  apply integralTopForm_eq_zero_of_mem_exactForms o
  exact (deRhamCohomology.mk_eq_zero_iff I k φ).mp (LinearMap.mem_ker.mp hφ)

/-- Integration on the actual de Rham cohomology of a compact oriented boundaryless
manifold. It is induced by the established integral, using the exact-form kernel of
the actual cycle-class map and Stokes' theorem. -/
def deRhamCohomology.integralₗ (o : Manifold.Orientation I M (Fin k)) :
    deRhamCohomology I M k →ₗ[ℝ] ℝ := by
  let q : closedForms I M k →ₗ[ℝ] deRhamCohomology I M k :=
    deRhamCohomology.mk I k
  let g : closedForms I M k →ₗ[ℝ] ℝ :=
    (SmoothForm.integralₗ o).comp (closedForms I M k).subtype
  have hq : Function.Surjective q := deRhamCohomology.mk_surjective I (M := M) k
  have hg : LinearMap.ker q ≤ LinearMap.ker g := ker_class_le_ker_integral o
  exact LinearMap.liftOfSurjective (R := ℝ) (M := closedForms I M k)
    (M₂ := deRhamCohomology I M k) (M₃ := ℝ) (f := q) hq ⟨g, hg⟩

/-- The de Rham integral of the class of a closed form is its actual oriented integral. -/
@[simp]
theorem deRhamCohomology.integralₗ_mk (o : Manifold.Orientation I M (Fin k))
    (φ : closedForms I M k) :
    deRhamCohomology.integralₗ o (deRhamCohomology.mk I k φ) = integralTopForm o φ.1.1 := by
  rw [deRhamCohomology.integralₗ, LinearMap.equivOfSurjective_apply]
  rfl

/-- Reversing the orientation negates the actual de Rham integration map. -/
@[simp]
theorem deRhamCohomology.integralₗ_neg_orientation
    (o : Manifold.Orientation I M (Fin k)) :
    deRhamCohomology.integralₗ (-o) = -deRhamCohomology.integralₗ o := by
  ext c
  obtain ⟨φ, rfl⟩ := deRhamCohomology.mk_surjective I (M := M) k c
  simp only [deRhamCohomology.integralₗ_mk, LinearMap.neg_apply,
    integralTopForm_neg]

/-- The representative evaluation law uniquely characterizes de Rham integration. -/
theorem deRhamCohomology.integralₗ_unique (o : Manifold.Orientation I M (Fin k))
    (L : deRhamCohomology I M k →ₗ[ℝ] ℝ)
    (hL : ∀ φ : closedForms I M k,
      L (deRhamCohomology.mk I k φ) = integralTopForm o φ.1.1) :
    L = deRhamCohomology.integralₗ o := by
  ext c
  obtain ⟨φ, rfl⟩ := deRhamCohomology.mk_surjective I (M := M) k c
  rw [hL, deRhamCohomology.integralₗ_mk]

end Cohomology
end TauCeti
