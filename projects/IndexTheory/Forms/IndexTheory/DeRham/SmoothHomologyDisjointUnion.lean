import IndexTheory.DeRham.SmoothSingularDisjointUnion
import IndexTheory.DeRham.SmoothRelativeHomology
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import IndexTheory.Algebra.HomologyExactColimits
import IndexTheory.Algebra.ModuleExactCoproducts

/-! # Smooth chains on disjoint unions of open sets

The actual inclusion maps from pairwise disjoint open sets exhibit the smooth chain complex
of their union as their categorical coproduct, for an arbitrary index type.
-/

noncomputable section

open Manifold CategoryTheory CategoryTheory.Limits TopologicalSpace Function
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

universe u v w

section ChainMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type u} [TopologicalSpace N] [ChartedSpace H' N]

/-- The homology map of the bundled smooth chain map agrees with the cycle-defined map. -/
theorem homologyMap_smoothChainHom (f : M → N) (hf : ContMDiff I J ∞ f) (k : ℕ) :
    HomologicalComplex.homologyMap (smoothChainHom f hf) k =
      ModuleCat.ofHom (smoothHomologyMap f hf k) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨z, rfl⟩ := smoothCycleClass_surjective k x
  exact (homologyMap_complexCycleClass (smoothChainHom f hf) k z).trans
    (smoothHomologyMap_smoothCycleClass f hf k z).symm

end ChainMap

section DisjointUnion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type v} (U : ι → Opens M)

/-- The cofan of actual inclusion maps in one smooth chain degree. -/
def smoothChainDisjointUnionCofan (k : ℕ) :
    Cofan (fun i => ModuleCat.of ℝ (SmoothChain I (U i) k)) :=
  Cofan.mk (ModuleCat.of ℝ (SmoothChain I (⨆ i, U i : Opens M) k))
    (fun i => ModuleCat.ofHom
      (smoothChainMap (Opens.inclusion (le_iSup U i)) (contMDiff_inclusion _) k))

variable {U}

private def disjointChainDesc (hU : Pairwise (Disjoint on U)) (k : ℕ)
    (s : Cofan (fun i => ModuleCat.of ℝ (SmoothChain I (U i) k))) :
    SmoothChain I (⨆ i, U i : Opens M) k →ₗ[ℝ] s.pt :=
  Finsupp.linearCombination ℝ fun σ =>
    s.inj (sdjIndex I hU σ)
      (Finsupp.single (sdjLift I σ (sdjIndex I hU σ) (sdjIndex_spec I hU σ)) 1)

private theorem disjointChainDesc_single (hU : Pairwise (Disjoint on U)) (k : ℕ)
    (s : Cofan (fun i => ModuleCat.of ℝ (SmoothChain I (U i) k)))
    (σ : SmoothSimplex I (⨆ i, U i : Opens M) k) (a : ℝ) (i : ι)
    (hi : ∀ x, (σ.1 x : M) ∈ U i) :
    disjointChainDesc I hU k s (Finsupp.single σ a) =
      s.inj i (Finsupp.single (sdjLift I σ i hi) a) := by
  rw [disjointChainDesc, Finsupp.linearCombination_single]
  have hindex := sdjIndex_eq I hU σ hi
  have h : ∀ (j : ι) (hj : ∀ x, (σ.1 x : M) ∈ U j), j = i →
      a • s.inj j (Finsupp.single (sdjLift I σ j hj) 1) =
        s.inj i (Finsupp.single (sdjLift I σ i hi) a) := by
    intro j hj hji
    subst j
    rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  exact h _ _ hindex

/-- Pairwise disjoint open sets form a coproduct in each smooth chain degree. -/
def smoothChainDisjointUnionIsColimit (hU : Pairwise (Disjoint on U)) (k : ℕ) :
    IsColimit (smoothChainDisjointUnionCofan I U k) :=
  Cofan.IsColimit.mk _
    (fun s => ModuleCat.ofHom (disjointChainDesc I hU k s))
    (fun s i => by
      apply ModuleCat.hom_ext
      apply Finsupp.lhom_ext
      intro σ a
      change disjointChainDesc I hU k s
        (smoothChainMap (Opens.inclusion (le_iSup U i)) (contMDiff_inclusion _) k
          (Finsupp.single σ a)) = s.inj i (Finsupp.single σ a)
      rw [smoothChainMap_single, disjointChainDesc_single I hU k s _ a i
        (fun x => (σ.1 x).2)]
      exact congrArg (fun τ => s.inj i (Finsupp.single τ a))
        (sdjLift_of_pushforward I σ _))
    (fun s m hm => by
      apply ModuleCat.hom_ext
      apply Finsupp.lhom_ext
      intro σ a
      let i := sdjIndex I hU σ
      let τ := sdjLift I σ i (sdjIndex_spec I hU σ)
      have he := congrArg (fun f => f (Finsupp.single τ a)) (hm i)
      change m (smoothChainMap (Opens.inclusion (le_iSup U i))
        (contMDiff_inclusion _) k (Finsupp.single τ a)) = _ at he
      rw [smoothChainMap_single, sdjLift_pushforward] at he
      change m (Finsupp.single σ a) = disjointChainDesc I hU k s (Finsupp.single σ a)
      rw [disjointChainDesc_single I hU k s σ a i (sdjIndex_spec I hU σ)]
      exact he)

variable (U)

/-- The cofan of actual inclusion maps of smooth chain complexes. -/
def smoothChainComplexDisjointUnionCofan : Cofan (fun i => smoothChainComplex I (U i)) :=
  Cofan.mk (smoothChainComplex I (⨆ i, U i : Opens M))
    (fun i => smoothChainHom (Opens.inclusion (le_iSup U i)) (contMDiff_inclusion _))

variable {U}

/-- The smooth chain complex of a union of pairwise disjoint opens is their coproduct. -/
def smoothChainComplexDisjointUnionIsColimit (hU : Pairwise (Disjoint on U)) :
    IsColimit (smoothChainComplexDisjointUnionCofan I U) :=
  HomologicalComplex.isColimitOfEval _ _ fun k =>
    (isColimitMapCoconeCofanMkEquiv
      (HomologicalComplex.eval (ModuleCat ℝ) (ComplexShape.down ℕ) k)
      (fun i => smoothChainComplex I (U i)) _).symm
        (smoothChainDisjointUnionIsColimit I hU k)

end DisjointUnion

section Homology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type u} (U : ι → Opens M)

/-- The cofan of actual inclusion maps in smooth singular homology. -/
def smoothHomologyDisjointUnionCofan (k : ℕ) :
    Cofan (fun i => smoothSingularHomology I (U i) k) :=
  Cofan.mk (smoothSingularHomology I (⨆ i, U i : Opens M) k)
    (fun i => ModuleCat.ofHom
      (smoothHomologyMap (Opens.inclusion (le_iSup U i)) (contMDiff_inclusion _) k))

variable {U}

/-- Smooth homology of a disjoint union of opens is the coproduct of their smooth homologies. -/
def smoothHomologyDisjointUnionIsColimit (hU : Pairwise (Disjoint on U)) (k : ℕ) :
    IsColimit (smoothHomologyDisjointUnionCofan I U k) := by
  letI : HasExactColimitsOfShape (Discrete ι) (ModuleCat.{u} ℝ) :=
    ModuleCat.hasExactColimitsOfShape_discrete ℝ ι
  letI := HomologicalComplex.homologyFunctor_preservesColimitsOfShape_of_exactColimits
    (J := Discrete ι) (C := ModuleCat.{u} ℝ) (ComplexShape.down ℕ) k
  have h := isColimitCofanMkObjOfIsColimit
    (HomologicalComplex.homologyFunctor (ModuleCat.{u} ℝ) (ComplexShape.down ℕ) k)
    (fun i => smoothChainComplex I (U i))
    (fun i => smoothChainHom (Opens.inclusion (le_iSup U i)) (contMDiff_inclusion _))
    (smoothChainComplexDisjointUnionIsColimit I hU)
  change IsColimit (Cofan.mk _ fun i => HomologicalComplex.homologyMap
    (smoothChainHom (Opens.inclusion (le_iSup U i)) (contMDiff_inclusion _)) k) at h
  simp only [homologyMap_smoothChainHom] at h
  exact h

end Homology

end IndexTheory.DeRham
