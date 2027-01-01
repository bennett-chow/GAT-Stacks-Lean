import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-! # Hilbert eigenbases for injective compact self-adjoint operators

The index uses the actual eigenvalues and the finite multiplicity of each
nonzero eigenspace. The resulting bundled basis supplies reconstruction and
Parseval in the original Hilbert space.
-/
noncomputable section
open Module.End
open scoped InnerProductSpace

namespace IndexTheory.Analysis
variable {𝕜 : Type*} [RCLike 𝕜]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
variable (T : V →L[𝕜] V) (hc : IsCompactOperator T)
  (hs : IsSelfAdjoint T) (hi : Function.Injective T)

omit [CompleteSpace V] in
include hi in
private theorem eigenvalue_ne_zero (μ : Eigenvalues T.toLinearMap) : (μ : 𝕜) ≠ 0 := by
  intro hμ
  have hz : eigenspace T.toLinearMap 0 = ⊥ := by
    rw [eigenspace_zero]
    exact LinearMap.ker_eq_bot.mpr hi
  apply μ.property
  change eigenspace T.toLinearMap (μ : 𝕜) = ⊥
  rw [hμ]
  exact hz

private def eigenspaceBasis (μ : Eigenvalues T.toLinearMap) :
    OrthonormalBasis (Fin (Module.finrank 𝕜 (eigenspace T.toLinearMap μ))) 𝕜
      (eigenspace T.toLinearMap μ) :=
  letI := ContinuousLinearMap.finite_dimensional_eigenspace hc (μ : 𝕜) (eigenvalue_ne_zero T hi μ)
  stdOrthonormalBasis 𝕜 (eigenspace T.toLinearMap μ)

private def eigenbasisVector
    (i : Σ μ : Eigenvalues T.toLinearMap,
      Fin (Module.finrank 𝕜 (eigenspace T.toLinearMap μ))) : V :=
  eigenspaceBasis T hc hi i.1 i.2

include hs in
private theorem eigenbasisVector_orthonormal : Orthonormal 𝕜 (eigenbasisVector T hc hi) := by
  exact hs.isSymmetric.orthogonalFamily_eigenspaces'.orthonormal_sigma_orthonormal
    (fun μ => (eigenspaceBasis T hc hi μ).orthonormal)

private theorem eigenspace_le_span_eigenbasisVector (μ : Eigenvalues T.toLinearMap) :
    eigenspace T.toLinearMap μ ≤ Submodule.span 𝕜 (Set.range (eigenbasisVector T hc hi)) := by
  intro x hx
  let b := eigenspaceBasis T hc hi μ
  have heq : (∑ j, (b.repr ⟨x, hx⟩ j) • (eigenbasisVector T hc hi ⟨μ, j⟩)) = x := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul, eigenbasisVector, b] using
      congrArg (fun z : eigenspace T.toLinearMap μ => (z : V)) (b.sum_repr ⟨x, hx⟩)
  rw [← heq]
  exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨⟨μ, j⟩, rfl⟩))

include hs in
private theorem eigenbasisVector_span_orthogonal :
    (Submodule.span 𝕜 (Set.range (eigenbasisVector T hc hi)))ᗮ = ⊥ := by
  have hle : (⨆ μ : 𝕜, eigenspace T.toLinearMap μ) ≤
      Submodule.span 𝕜 (Set.range (eigenbasisVector T hc hi)) := by
    refine iSup_le (fun μ => ?_)
    by_cases hμ : eigenspace T.toLinearMap μ = ⊥
    · rw [hμ]
      exact bot_le
    · exact eigenspace_le_span_eigenbasisVector T hc hi ⟨μ, hμ⟩
  have ho := Submodule.orthogonal_le hle
  rw [ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc hs.isSymmetric] at ho
  exact le_antisymm ho bot_le

/-- A Hilbert basis of actual eigenvectors for an injective compact self-adjoint operator. -/
def injectiveCompactSelfAdjointEigenbasis :
    HilbertBasis
      (Σ μ : Eigenvalues T.toLinearMap,
        Fin (Module.finrank 𝕜 (eigenspace T.toLinearMap μ))) 𝕜 V :=
  HilbertBasis.mkOfOrthogonalEqBot
    (eigenbasisVector_orthonormal T hc hs hi)
    (eigenbasisVector_span_orthogonal T hc hs hi)

/-- Every basis vector has the actual eigenvalue carried by its index. -/
theorem injectiveCompactSelfAdjointEigenbasis_apply
    (i : Σ μ : Eigenvalues T.toLinearMap,
      Fin (Module.finrank 𝕜 (eigenspace T.toLinearMap μ))) :
    T (injectiveCompactSelfAdjointEigenbasis T hc hs hi i) =
      (i.1 : 𝕜) • injectiveCompactSelfAdjointEigenbasis T hc hs hi i := by
  have heq : injectiveCompactSelfAdjointEigenbasis T hc hs hi i =
      eigenbasisVector T hc hi i :=
    congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) i
  rw [heq]
  exact mem_eigenspace_iff.mp (eigenspaceBasis T hc hi i.1 i.2).property

end IndexTheory.Analysis
