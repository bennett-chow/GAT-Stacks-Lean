import IndexTheory.Index.OrbitLineMayerVietoris
import IndexTheory.Index.IntegralRelativeClassUniqueness
import IndexTheory.Index.OrbitLineRestrictedChartLowVanishing
import Mathlib.Tactic.Linter

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.OrbitLineUniqueClassGluing
open CategoryTheory CategoryTheory.Limits Set Topology Bundle OrbitPrincipalFiber OrbitAssociatedLine
open DifferentialGeometry.Topology OrbitLineSmallPair
open IntegralRelativeMayerVietoris IntegralRelativeMayerVietorisTerms OrbitLineMayerVietoris
open RelativeMayerVietorisRestrictionMaps RelativeMayerVietorisOverlapMaps HomologicalComplex
variable {X : Type} [MulAction Circle X] [IsCancelSMul Circle X] [TopologicalSpace X]
  [FiberBundle Circle (Fiber (X := X))] [Bundle.IsPrincipalBundle (Fiber (X := X))]

/-- Compatible original H² classes glue uniquely if their entire overlap
lies in one actual principal chart. The required H¹ vanishing is constructed;
no contractibility or good-cover assumption is imposed on that overlap. -/
theorem glue_unique (n : ℤ) (A B : Set (QuotientBase (X := X)))
    (hA : IsOpen A) (hB : IsOpen B) (hcover : A ∪ B = univ)
    (e : Bundle.Trivialization Circle (π Circle (Fiber (X := X))))
    [MemTrivializationAtlas e] (hAB : A ∩ B ⊆ e.baseSet) :
    let S := puncturedTotal (X := X) n
    let U := totalSet n A
    let V := totalSet n B
    ∀ (a : integralRelativeCohomology 2 (onSubspace U S))
      (b : integralRelativeCohomology 2 (onSubspace V S)),
      homologyMap (leftRestriction S U V) 2 a = homologyMap (rightRestriction S U V) 2 b →
      ∃! x : integralRelativeCohomology 2 S,
        homologyMap (restriction S U) 2 x = a ∧ homologyMap (restriction S V) 2 x = b := by
  intro S U V
  have hU : IsOpen U := hA.preimage (FiberBundle.continuous_proj ℂ (Line (X := X) n))
  have hV : IsOpen V := hB.preimage (FiberBundle.continuous_proj ℂ (Line (X := X) n))
  have hc : U ∪ V=univ := by
    ext p
    change (p.proj ∈ A ∨ p.proj ∈ B) ↔ True
    have hp : p.proj ∈ A ∪ B := hcover.symm ▸ mem_univ p.proj
    exact iff_true_intro hp
  intro a b hab
  have hvan : Subsingleton (integralRelativeCohomology 1 (onSubspace (U ∩ V) S)) :=
    (OrbitLineRestrictedChartLowVanishing.zero_and_one n e (A ∩ B) hAB).2
  let := hvan
  exact IntegralRelativeClassUniqueness.existsUnique S U V hU hV hc 1
    (ModuleCat.isZero_of_subsingleton _) a b hab

end IndexTheory.Index.OrbitLineUniqueClassGluing
#lint- only unusedArguments simpNF checkType synTaut
