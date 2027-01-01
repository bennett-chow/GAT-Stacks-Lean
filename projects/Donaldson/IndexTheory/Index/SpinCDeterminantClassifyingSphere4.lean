import IndexTheory.Index.SpinCDeterminantClassifyingCoordinates4
import IndexTheory.Donaldson.ComplexProjectiveLink
import Mathlib.Tactic.Linter

/-! Normalize the actual nonzero finite coordinate vector. The resulting
map lands in the genuine finite complex unit sphere and intertwines the
original determinant circle action with the weight-one sphere action. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.Spin4.DeterminantClassifyingSphere4
open Bundle Set Topology
open scoped Manifold ContDiff
open DeterminantCircle4 DeterminantClassifyingCoordinates4
open IndexTheory.Donaldson.ComplexProjectiveLink
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M]
  {ι : Type*} (C : SpinCCocycle4 I M ι)
  (ρ : SmoothPartitionOfUnity ι I M univ) (hρ : ρ.IsSubordinate C.baseSet)

def sphereMap (p : (circleCore C).TotalSpace) : UnitSphere (Active ρ → ℂ) :=
  normalize ⟨vector C ρ p,vector_ne_zero C ρ p⟩

include hρ in
theorem continuous_sphereMap : Continuous (sphereMap C ρ) :=
  continuous_normalize.comp ((continuous_vector C ρ hρ).subtype_mk _)

theorem sphereMap_equivariant (z : Circle) (p : (circleCore C).TotalSpace) :
    sphereMap C ρ (z • p) = z • sphereMap C ρ p := by
  apply Subtype.ext
  change ((‖vector C ρ (z • p)‖ : ℂ)⁻¹) • vector C ρ (z • p) =
    (z : ℂ) • (((‖vector C ρ p‖ : ℂ)⁻¹) • vector C ρ p)
  rw [vector_equivariant, norm_smul, z.norm_coe, one_mul]
  exact smul_comm _ _ _

theorem projection_sphereMap (p : (circleCore C).TotalSpace) :
    projection (sphereMap C ρ p) =
      Projectivization.mk ℂ (vector C ρ p) (vector_ne_zero C ρ p) :=
  projection_normalize _

end IndexTheory.Index.Spin4.DeterminantClassifyingSphere4
#lint- only unusedArguments simpNF checkType synTaut
