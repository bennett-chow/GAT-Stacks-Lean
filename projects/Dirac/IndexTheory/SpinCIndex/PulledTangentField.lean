import DifferentialGeometry.Bundle.TangentSpace
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.VectorField.Pullback

/-! Pull a genuine tangent field back through the SAME chart. The resulting
model directions retain their original differential image and real regularity.
No orthonormality or radial gauge is asserted for these changing directions. -/

noncomputable section
open Bundle DifferentialGeometry Filter Set
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex
variable {E H M D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- The actual inverse differential of the supplied chart applied to a tangent field. -/
def pulledTangentDirection (Φ : PartialDiffeomorph 𝓘(ℝ, D) I D M ∞)
    (X : ∀ y : M, TangentSpace I y) (z : D) : D :=
  tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, D)) z
    (VectorField.mpullback 𝓘(ℝ, D) I Φ X z)

private theorem chart_mdifferentiable
    (Φ : PartialDiffeomorph 𝓘(ℝ, D) I D M ∞) :
    Φ.toOpenPartialHomeomorph.MDifferentiable 𝓘(ℝ, D) I :=
  ⟨Φ.mdifferentiableOn (by simp), Φ.symm.mdifferentiableOn (by simp)⟩

/-- The changing model direction maps to the SAME original tangent vector. -/
theorem mfderiv_pulledTangentDirection
    (Φ : PartialDiffeomorph 𝓘(ℝ, D) I D M ∞)
    (X : ∀ y : M, TangentSpace I y) {z : D} (hz : z ∈ Φ.source) :
    mfderiv 𝓘(ℝ, D) I Φ z
      ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, D)) z).symm
        (pulledTangentDirection Φ X z)) = X (Φ z) := by
  have hi : (mfderiv 𝓘(ℝ, D) I Φ z).IsInvertible :=
    ⟨(chart_mdifferentiable Φ).mfderiv hz, rfl⟩
  simp only [pulledTangentDirection, ContinuousLinearEquiv.symm_apply_apply,
    VectorField.mpullback_apply]
  exact (hi.inverse_apply_eq.mp rfl).symm

/-- At a point where the tangent field matches a prescribed chart direction,
its pulled direction is exactly that direction. -/
theorem pulledTangentDirection_eq_of_image
    (Φ : PartialDiffeomorph 𝓘(ℝ, D) I D M ∞)
    (X : ∀ y : M, TangentSpace I y) {z : D} (hz : z ∈ Φ.source)
    (v : D) (hX : X (Φ z) = mfderiv 𝓘(ℝ, D) I Φ z
      ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, D)) z).symm v)) :
    pulledTangentDirection Φ X z = v := by
  apply (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, D)) z).symm.injective
  apply (chart_mdifferentiable Φ).mfderiv_injective hz
  exact (mfderiv_pulledTangentDirection Φ X hz).trans hX

variable [IsManifold I ∞ M] [CompleteSpace D]

/-- Pullback through the fixed smooth chart preserves finite real regularity
on its source. No smooth extension outside that source is used. -/
theorem contDiffAt_pulledTangentDirection
    (Φ : PartialDiffeomorph 𝓘(ℝ, D) I D M ∞)
    (X : ∀ y : M, TangentSpace I y) {z : D} (hz : z ∈ Φ.source)
    {n : ℕ} (hX : ContMDiffAt I (I.prod 𝓘(ℝ, E)) n (T% X) (Φ z)) :
    ContDiffAt ℝ n (pulledTangentDirection Φ X) z := by
  have hi : (mfderiv 𝓘(ℝ, D) I Φ z).IsInvertible :=
    ⟨(chart_mdifferentiable Φ).mfderiv hz, rfl⟩
  have hΦ := (Φ.contMDiffOn z hz).contMDiffAt (Φ.open_source.mem_nhds hz)
  exact contMDiffAt_vectorSpace_iff_contDiffAt.mp
    (hX.mpullback_vectorField_preimage hΦ hi (by simp))

/-- The same pulled directions are C^n throughout the supplied chart source. -/
theorem contDiffOn_pulledTangentDirection
    (Φ : PartialDiffeomorph 𝓘(ℝ, D) I D M ∞)
    (X : ∀ y : M, TangentSpace I y) {n : ℕ}
    (hX : ContMDiffOn I (I.prod 𝓘(ℝ, E)) n (T% X) Φ.target) :
    ContDiffOn ℝ n (pulledTangentDirection Φ X) Φ.source := by
  intro z hz
  exact (contDiffAt_pulledTangentDirection Φ X hz
    ((hX (Φ z) (Φ.map_source hz)).contMDiffAt
      (Φ.open_target.mem_nhds (Φ.map_source hz)))).contDiffWithinAt

end IndexTheory.SpinCIndex
