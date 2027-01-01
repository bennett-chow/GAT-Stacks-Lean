import Continuation.SignatureRelativeSmooth.Quotient

/-! Chains in an open submanifold agree with the chains supported there. -/

noncomputable section

open Manifold DifferentialGeometry CategoryTheory TopologicalSpace
open scoped Manifold ContDiff

namespace IndexTheory.DeRham
universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

/-- Chains of an open subset `A` are the chains of `M` carried by `A`. -/
def openChainsEquiv (A : Opens M) (k : ℕ) :
    SmoothChain I A k ≃ₗ[ℝ] chainsIn I (A : Set M) k :=
  LinearEquiv.ofBijective
    ((smoothChainMap (Subtype.val : A → M) contMDiff_subtype_val k).codRestrict
      (chainsIn I (A : Set M) k) smoothChainMap_val_mem_chainsIn)
    ⟨fun _ _ h => smoothChainMap_val_injective A k (congrArg Subtype.val h), fun z =>
      let ⟨c, hc⟩ := exists_smoothChainMap_val_eq z.2
      ⟨c, Subtype.ext hc⟩⟩

theorem openChainsEquiv_apply (A : Opens M) (k : ℕ) (c : SmoothChain I A k) :
    (openChainsEquiv A k c : SmoothChain I M k) =
      smoothChainMap (Subtype.val : A → M) contMDiff_subtype_val k c :=
  rfl

variable (I) in
/-- The chain complex of an open subset `A` is isomorphic to the subcomplex of chains of `M`
carried by `A`. -/
def openChainsIso (A : Opens M) : smoothChainComplex I A ≅ chainsInComplex I M (A : Set M) :=
  HomologicalComplex.Hom.isoOfComponents (fun k => (openChainsEquiv A k).toModuleIso)
    fun i j hij => by
      have hj : j + 1 = i := hij
      subst hj
      rw [smoothChainComplex_d, chainsInComplex_d]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro c
      apply Subtype.ext
      exact smoothBoundary_smoothChainMap _ _ j c

end IndexTheory.DeRham
