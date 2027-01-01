import DifferentialGeometry.Topology.LocalDegree.LinearSphere
import DifferentialGeometry.Topology.Manifold.SphereDirection

/-! # The normalized invertible linear sphere map is a diffeomorphism -/
noncomputable section
open Set Metric Manifold Module
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.LocalDegree
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {n m : ℕ} [Fact (finrank ℝ E = n+1)] [Fact (finrank ℝ F = m+1)]

/-- Smoothness of the existing normalized linear sphere map. -/
theorem contMDiff_linearSphereMap (A : E ≃L[ℝ] F) :
    ContMDiff (𝓡 n) (𝓡 m) ∞ (linearSphereMap A) := by
  have hA : ContMDiff (𝓡 n) 𝓘(ℝ,F) ∞
      (fun v : sphere (0 : E) 1 => A (v : E)) :=
    A.toContinuousLinearMap.contMDiff.comp contMDiff_coe_sphere
  have hne (v : sphere (0 : E) 1) : A (v : E) ≠ 0 :=
    mt A.map_eq_zero_iff.mp (ne_zero_of_mem_unit_sphere v)
  have hn : ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) ∞
      (fun v : sphere (0 : E) 1 => ‖A (v : E)‖) :=
    fun v => (contDiffAt_norm ℝ (hne v)).contMDiffAt.comp v (hA v)
  have hni := hn.inv₀ (fun v => norm_ne_zero_iff.mpr (hne v))
  have h := (hni.smul hA).codRestrict_sphere (n := m)
    (fun v => mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (hne v)))
  convert h using 1
  funext v
  apply Subtype.ext
  exact linearSphereMap_apply A v

/-- The existing normalized linear sphere homeomorphism with smooth maps in both directions. -/
def linearSphereDiffeomorph (A : E ≃L[ℝ] F) :
    sphere (0 : E) 1 ≃ₘ⟮𝓡 n, 𝓡 m⟯ sphere (0 : F) 1 where
  toEquiv := (linearSphereHomeomorph A).toEquiv
  contMDiff_toFun := contMDiff_linearSphereMap A
  contMDiff_invFun := contMDiff_linearSphereMap A.symm

@[simp]
theorem linearSphereDiffeomorph_apply (A : E ≃L[ℝ] F) (v : sphere (0 : E) 1) :
    linearSphereDiffeomorph (n := n) (m := m) A v = linearSphereMap A v := rfl

@[simp]
theorem linearSphereDiffeomorph_symm (A : E ≃L[ℝ] F) :
    (linearSphereDiffeomorph (n := n) (m := m) A).symm =
      linearSphereDiffeomorph (n := m) (m := n) A.symm := rfl

end DifferentialGeometry.LocalDegree
