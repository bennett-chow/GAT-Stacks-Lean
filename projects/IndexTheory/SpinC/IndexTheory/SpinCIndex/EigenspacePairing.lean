import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Pairing the nonzero eigenspaces of two composites

For linear maps `f : V → W` and `g : W → V`, the actual restriction of `f`
identifies the eigenspaces of `g ∘ f` and `f ∘ g` at a nonzero eigenvalue.
Its inverse is the restriction of `μ⁻¹ • g`. No finite-dimensionality,
boundedness or adjoint assumption is needed for this algebraic result.

The spin-c application uses the smooth chiral Dirac operators. Identifying
these smooth eigenspaces with the completed spectral realization is a separate
regularity obligation. This file makes no geometric heat-kernel claim.
-/

noncomputable section

namespace LinearMap

open Module.End

variable {𝕜 V W : Type*} [Field 𝕜]
  [AddCommGroup V] [Module 𝕜 V] [AddCommGroup W] [Module 𝕜 W]

/-- Restricting the first map pairs the two composite eigenspaces at a
nonzero eigenvalue. The inverse is explicitly the scaled second map. -/
def eigenspaceCompEquiv (f : V →ₗ[𝕜] W) (g : W →ₗ[𝕜] V)
    (μ : 𝕜) (hμ : μ ≠ 0) :
    eigenspace (g.comp f) μ ≃ₗ[𝕜] eigenspace (f.comp g) μ where
  toFun x := ⟨f x, by
    apply mem_eigenspace_iff.mpr
    have hx := mem_eigenspace_iff.mp x.property
    change g (f (x : V)) = μ • (x : V) at hx
    change f (g (f (x : V))) = μ • f (x : V)
    rw [hx, map_smul]⟩
  invFun y := ⟨μ⁻¹ • g y, by
    apply mem_eigenspace_iff.mpr
    have hy := mem_eigenspace_iff.mp y.property
    change f (g (y : W)) = μ • (y : W) at hy
    change g (f (μ⁻¹ • g (y : W))) = μ • (μ⁻¹ • g (y : W))
    rw [map_smul, map_smul, hy, map_smul]
    simp only [smul_smul, inv_mul_cancel₀ hμ, mul_inv_cancel₀ hμ, one_smul]⟩
  left_inv x := by
    apply Subtype.ext
    change μ⁻¹ • g (f (x : V)) = (x : V)
    have hx := mem_eigenspace_iff.mp x.property
    change g (f (x : V)) = μ • (x : V) at hx
    rw [hx, smul_smul, inv_mul_cancel₀ hμ, one_smul]
  right_inv y := by
    apply Subtype.ext
    change f (μ⁻¹ • g (y : W)) = (y : W)
    have hy := mem_eigenspace_iff.mp y.property
    change f (g (y : W)) = μ • (y : W) at hy
    rw [map_smul, hy, smul_smul, inv_mul_cancel₀ hμ, one_smul]
  map_add' x y := by
    apply Subtype.ext
    exact f.map_add x y
  map_smul' a x := by
    apply Subtype.ext
    exact f.map_smul a x

/-- The forward eigenspace identification is the given first operator. -/
@[simp]
theorem eigenspaceCompEquiv_apply (f : V →ₗ[𝕜] W) (g : W →ₗ[𝕜] V)
    (μ : 𝕜) (hμ : μ ≠ 0) (x : eigenspace (g.comp f) μ) :
    (eigenspaceCompEquiv f g μ hμ x : W) = f x := rfl

/-- The inverse identification is the given second operator divided by the
same nonzero eigenvalue. -/
@[simp]
theorem eigenspaceCompEquiv_symm_apply (f : V →ₗ[𝕜] W) (g : W →ₗ[𝕜] V)
    (μ : 𝕜) (hμ : μ ≠ 0) (y : eigenspace (f.comp g) μ) :
    ((eigenspaceCompEquiv f g μ hμ).symm y : V) = μ⁻¹ • g y := rfl

/-- The two composite eigenspaces have equal finite ranks at every nonzero
eigenvalue. The equivalence also applies when the spaces are infinite. -/
theorem finrank_eigenspace_comp_eq (f : V →ₗ[𝕜] W) (g : W →ₗ[𝕜] V)
    (μ : 𝕜) (hμ : μ ≠ 0) :
    Module.finrank 𝕜 (eigenspace (g.comp f) μ) =
      Module.finrank 𝕜 (eigenspace (f.comp g) μ) :=
  (eigenspaceCompEquiv f g μ hμ).finrank_eq

end LinearMap
