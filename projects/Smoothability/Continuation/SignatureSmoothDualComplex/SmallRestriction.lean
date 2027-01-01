import Continuation.SignatureSmoothDualComplex.ComplexIso
import Continuation.SignatureSmoothSubdivision.SmallChainComplex
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Restriction of original smooth cochains to the dual of the native small-chain complex. -/
noncomputable section
open CategoryTheory
open scoped Manifold

namespace IndexTheory.DeRham

universe u

/-- Dualizing a quasi-isomorphism of nonnegative real chain complexes preserves its
quasi-isomorphism property. All of their terms are projective vector spaces. -/
theorem quasiIso_linearYonedaMap_of_real_quasiIso {K L : ChainComplex (ModuleCat.{u} ℝ) ℕ}
    (f : K ⟶ L) (hf : QuasiIso f) (Y : ModuleCat.{u} ℝ) :
    QuasiIso ((TauCeti.ChainComplex.linearYonedaFunctor ℝ Y).map f.op) := by
  obtain ⟨e, he⟩ := (ChainComplex.quasiIso_iff_of_projective f).mp hf
  rw [← he]
  exact (e.linearYonedaFunctorMap ℝ Y).quasiIso_hom

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} (U : ι → Set M)

/-- The dual of the actual small-chain inclusion is a quasi-isomorphism for every open cover. -/
theorem quasiIso_dual_smoothSmallChainInclusion (hU : ∀ i, IsOpen (U i))
    (hcov : ∀ x, ∃ i, x ∈ U i) :
    QuasiIso ((TauCeti.ChainComplex.linearYonedaFunctor ℝ (ModuleCat.of ℝ ℝ)).map
      (smoothSmallChainInclusion I M U).op) :=
  quasiIso_linearYonedaMap_of_real_quasiIso _
    (quasiIso_smoothSmallChainInclusion (I := I) U hU hcov) _

/-- An original smooth cochain acts on small chains by restriction of Kronecker evaluation. -/
def smoothCochainRestrictToSmallDual :
    smoothCochainComplex I M ⟶ (smoothSmallChainComplex I M U).linearYonedaObj ℝ
      (ModuleCat.of ℝ ℝ) :=
  (smoothCochainDualComplexIso I M).hom ≫
    (TauCeti.ChainComplex.linearYonedaFunctor ℝ (ModuleCat.of ℝ ℝ)).map
      (smoothSmallChainInclusion I M U).op

theorem smoothCochainRestrictToSmallDual_apply (k : ℕ) (g : SmoothCochain I M k)
    (z : smallChains I U k) :
    ((smoothCochainRestrictToSmallDual I M U).f k g : (smoothSmallChainComplex I M U).X k ⟶
      ModuleCat.of ℝ ℝ).hom z = kroneckerChain I M k g z.val := rfl

/-- The cochain restriction used by integration in Mayer–Vietoris induces a cohomology
isomorphism in every degree, including zero. -/
theorem quasiIso_smoothCochainRestrictToSmallDual (hU : ∀ i, IsOpen (U i))
    (hcov : ∀ x, ∃ i, x ∈ U i) : QuasiIso (smoothCochainRestrictToSmallDual I M U) := by
  exact quasiIso_comp (smoothCochainDualComplexIso I M).hom
    ((TauCeti.ChainComplex.linearYonedaFunctor ℝ (ModuleCat.of ℝ ℝ)).map
      (smoothSmallChainInclusion I M U).op)
    (hφ := quasiIso_of_isIso (smoothCochainDualComplexIso I M).hom)
    (hφ' := quasiIso_dual_smoothSmallChainInclusion I M U hU hcov)

end IndexTheory.DeRham
