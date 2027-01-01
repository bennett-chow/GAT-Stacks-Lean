import Continuation.SignatureUnifiedDeRham.DeRhamClassLaws

/-! The image of a closed representative under a morphism of real cochain complexes. -/
noncomputable section
open Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm CategoryTheory
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

universe u v w t

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type v} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type w} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [BoundarylessManifold I N]

theorem djClosedFormToDeRham_homologyι (k : ℕ)
    (α : (exteriorDerivativeLinearMap (IM := I) (M := N) k).ker) :
    ((deRhamCochainComplex (IM := I) (M := N)).homologyι k).hom (closedFormToDeRham k α) =
      ((deRhamCochainComplex (IM := I) (M := N)).pOpcycles k).hom
        (α : DifferentialForm I N k) := by
  let C := deRhamCochainComplex (IM := I) (M := N)
  let incl : ModuleCat.of ℝ (exteriorDerivativeLinearMap (IM := I) (M := N) k).ker ⟶
      C.X k := ModuleCat.ofHom (exteriorDerivativeLinearMap k).ker.subtype
  have hi : incl ≫ C.d k (k + 1) = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro β
    change C.d k (k + 1) (β : DifferentialForm I N k) = 0
    rw [deRhamCochainComplex_d]
    exact β.property
  have h : (C.liftCycles incl (k + 1) (by simp) hi) ≫
      C.homologyπ k ≫ C.homologyι k = incl ≫ C.pOpcycles k := by
    rw [HomologicalComplex.homology_π_ι, ← Category.assoc,
      HomologicalComplex.liftCycles_i]
  exact congrArg (fun f => f.hom α) h

theorem homologyMap_eq_of_representatives {K L : CochainComplex (ModuleCat.{t} ℝ) ℕ} (φ : K ⟶ L)
    (k : ℕ) {x : K.homology k} {y : L.homology k} {z : K.X k}
    (hx : K.homologyι k x = K.pOpcycles k z) (hy : L.homologyι k y = L.pOpcycles k (φ.f k z)) :
    HomologicalComplex.homologyMap φ k x = y := by
  apply (ModuleCat.mono_iff_injective (L.homologyι k)).mp inferInstance
  rw [hy]
  have h1 := congrArg (fun g => g x) (HomologicalComplex.homologyι_naturality (φ := φ) (i := k))
  have h2 := congrArg (fun g => g z) (HomologicalComplex.p_opcyclesMap (φ := φ) (i := k))
  exact h1.trans ((congrArg (HomologicalComplex.opcyclesMap φ k) hx).trans h2)

end IndexTheory.DeRham
