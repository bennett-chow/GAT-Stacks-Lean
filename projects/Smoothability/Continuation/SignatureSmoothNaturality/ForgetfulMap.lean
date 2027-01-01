import Continuation.SignatureSmoothNaturality.HomologyMap
import Continuation.SignatureSmoothHomology.Forgetful

/-! Forgetting smoothness commutes with pushforward on the original chains and classes. -/
noncomputable section

open Manifold CategoryTheory
open scoped Manifold ContDiff Simplicial

namespace IndexTheory.DeRham
universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type u} [TopologicalSpace N] [ChartedSpace G N]

/-- The continuous singular chain associated to a simplex respects smooth pushforward. -/
theorem SmoothSimplex.toSingularChain_pushforward {k : ℕ} (σ : SmoothSimplex I M k)
    (f : M → N) (hf : ContMDiff I J ∞ f) :
    (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} ℝ)).obj
      (ModuleCat.of ℝ (ULift.{u} ℝ))).map
        (TopCat.ofHom (⟨f, hf.continuous⟩ : C(M, N)))).f k σ.toSingularChain =
      (σ.pushforward f hf).toSingularChain := by
  have h := congrArg (fun g : ModuleCat.of ℝ (ULift.{u} ℝ) ⟶
      ((TopCat.toSSet.obj (TopCat.of N)).chainComplex
        (ModuleCat.of ℝ (ULift.{u} ℝ))).X k => g (ULift.up 1))
    (SSet.ι_chainComplexMap_f (TopCat.toSSet.obj (TopCat.of M))
      (TopCat.toSSet.obj (TopCat.of N))
      (TopCat.toSSet.map (TopCat.ofHom (⟨f, hf.continuous⟩ : C(M, N))))
      (ModuleCat.of ℝ (ULift.{u} ℝ)) σ.toSingularSimplex)
  exact h

/-- Forgetting smoothness commutes with pushforward of chains along a smooth map. -/
theorem smoothToSingularChain_natural (f : M → N) (hf : ContMDiff I J ∞ f) (k : ℕ)
    (c : SmoothChain I M k) :
    smoothToSingularChain k (smoothChainMap f hf k c) =
      (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} ℝ)).obj
        (ModuleCat.of ℝ (ULift.{u} ℝ))).map
          (TopCat.ofHom (⟨f, hf.continuous⟩ : C(M, N)))).f k (smoothToSingularChain k c) := by
  have h : (smoothToSingularChain k).comp (smoothChainMap f hf k) =
      ((SSet.chainComplexMap
        (TopCat.toSSet.map (TopCat.ofHom (⟨f, hf.continuous⟩ : C(M, N))))
        (ModuleCat.of ℝ (ULift.{u} ℝ))).f k).hom.comp
            (smoothToSingularChain k) := by
    apply Finsupp.lhom_ext
    intro σ a
    rw [LinearMap.comp_apply, LinearMap.comp_apply, smoothChainMap_single,
      smoothToSingularChain_single, smoothToSingularChain_single, map_smul]
    exact congrArg (fun z => a • z) (σ.toSingularChain_pushforward f hf).symm
  exact LinearMap.congr_fun h c

/-- The smooth-to-continuous homology comparison is natural under smooth maps. -/
theorem smoothToSingularHomologyMap_natural (f : M → N) (hf : ContMDiff I J ∞ f)
    (k : ℕ) (x : smoothSingularHomology I M k) :
    smoothToSingularHomologyMap k (smoothHomologyMap f hf k x) =
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℝ) k).obj
        (ModuleCat.of ℝ (ULift.{u} ℝ))).map
          (TopCat.ofHom (⟨f, hf.continuous⟩ : C(M, N))))
            (smoothToSingularHomologyMap k x) := by
  obtain ⟨z, rfl⟩ := smoothCycleClass_surjective k x
  let φ := ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} ℝ)).obj
    (ModuleCat.of ℝ (ULift.{u} ℝ))).map
      (TopCat.ofHom (⟨f, hf.continuous⟩ : C(M, N)))
  let D := (TopCat.toSSet.obj (TopCat.of N)).chainComplex
    (ModuleCat.of ℝ (ULift.{u} ℝ))
  apply (ModuleCat.mono_iff_injective (D.homologyι k)).mp inferInstance
  rw [smoothHomologyMap_smoothCycleClass]
  change D.homologyι k (smoothToSingularHomologyMap k
    (smoothCycleClass k (smoothCyclesMap f hf k z))) =
      D.homologyι k (HomologicalComplex.homologyMap φ k
        (smoothToSingularHomologyMap k (smoothCycleClass k z)))
  rw [smoothToSingularHomologyMap_homologyι]
  have h := congrArg (fun g => g (smoothToSingularHomologyMap k (smoothCycleClass k z)))
    (HomologicalComplex.homologyι_naturality φ k)
  change _ = (HomologicalComplex.opcyclesMap φ k)
    (((TopCat.toSSet.obj (TopCat.of M)).chainComplex
      (ModuleCat.of ℝ (ULift.{u} ℝ))).homologyι k
        (smoothToSingularHomologyMap k (smoothCycleClass k z))) at h
  rw [smoothToSingularHomologyMap_homologyι] at h
  have hp := congrArg (fun g => g (smoothToSingularChain k z.val))
    (HomologicalComplex.p_opcyclesMap φ k)
  exact (congrArg (D.pOpcycles k) (smoothToSingularChain_natural f hf k z.val)).trans
    (hp.symm.trans h.symm)

end IndexTheory.DeRham
