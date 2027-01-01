import IndexTheory.Index.CircleCoordinateBundle
import IndexTheory.Donaldson.ComplexProjectiveLink
import Mathlib.Tactic.Linter

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.SphereOrbitPrincipalBundle
open Set Topology Bundle OrbitPrincipalFiber
open IndexTheory.Donaldson.ComplexProjectiveLink
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Actual bounded linear coordinates on the original unit sphere. -/
def coordinate (ℓ : E →L[ℂ] ℂ) : C(UnitSphere E, ℂ) :=
  ⟨fun x => ℓ x.val, ℓ.continuous.comp continuous_subtype_val⟩

theorem coordinate_equivariant : ∀ (ℓ : E →L[ℂ] ℂ) (z : Circle) (x : UnitSphere E),
    coordinate ℓ (z • x) = (z : ℂ) * coordinate ℓ x := by
  intro ℓ z x
  change ℓ ((z : ℂ) • x.val) = (z : ℂ) * ℓ x.val
  rw [map_smul, smul_eq_mul]

/-- Hahn–Banach detects every point of the literal sphere, including in the
zero-dimensional case where the sphere is empty. -/
theorem coordinate_cover : ∀ x : UnitSphere E, ∃ ℓ : E →L[ℂ] ℂ, coordinate ℓ x ≠ 0 := by
  intro x
  have hn : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  obtain ⟨ℓ, _, hℓ⟩ := exists_dual_vector ℂ x.val (by simp [hn])
  refine ⟨ℓ, ?_⟩
  change ℓ x.val ≠ 0
  rw [hℓ, hn]
  simp

theorem freeAction : IsCancelSMul Circle (UnitSphere E) :=
  CircleCoordinateBundle.freeAction coordinate coordinate_equivariant coordinate_cover

/-- The native phase atlas is built on the original sphere orbit fibers. -/
@[instance_reducible] def fiberBundle : FiberBundle Circle (Fiber (X := UnitSphere E)) :=
  CircleCoordinateBundle.fiberBundle coordinate coordinate_equivariant coordinate_cover

theorem principalBundle :
    let := freeAction (E := E)
    let := fiberBundle (E := E)
    Bundle.IsPrincipalBundle (Fiber (X := UnitSphere E)) :=
  CircleCoordinateBundle.principalBundle coordinate coordinate_equivariant coordinate_cover

/-- Compactness is transported along the existing genuine quotient homeomorphism. -/
theorem compactQuotient [FiniteDimensional ℂ E] :
    CompactSpace (QuotientBase (X := UnitSphere E)) := by
  let := compactSpace_projectivization (E := E)
  exact (quotientHomeomorph (E := E)).symm.compactSpace

end IndexTheory.Index.SphereOrbitPrincipalBundle
#lint- only unusedArguments simpNF checkType synTaut
