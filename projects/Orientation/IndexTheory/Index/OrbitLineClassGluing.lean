import IndexTheory.Index.OrbitLineMayerVietoris
import IndexTheory.Index.IntegralRelativeClassGluing
import Mathlib.Tactic.Linter

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.OrbitLineClassGluing
open CategoryTheory CategoryTheory.Limits Set Topology Bundle OrbitPrincipalFiber OrbitAssociatedLine
open DifferentialGeometry.Topology OrbitLineSmallPair
open IntegralRelativeMayerVietoris IntegralRelativeMayerVietorisTerms OrbitLineMayerVietoris
open RelativeMayerVietorisRestrictionMaps RelativeMayerVietorisOverlapMaps HomologicalComplex
universe u
variable {X : Type u} [MulAction Circle X] [IsCancelSMul Circle X] [TopologicalSpace X]
  [FiberBundle Circle (Fiber (X := X))] [Bundle.IsPrincipalBundle (Fiber (X := X))]

/-- Compatible original classes over two actual open base sets glue on the
SAME native associated line for every integer weight and cohomology degree.
Whole-overlap compatibility is retained explicitly. -/
theorem glue (n : ℤ) (A B : Set (QuotientBase (X := X)))
    (hA : IsOpen A) (hB : IsOpen B) (hcover : A ∪ B = univ) :
    let S := puncturedTotal (X := X) n
    let U := totalSet n A
    let V := totalSet n B
    ∀ (k : ℕ) (a : integralRelativeCohomology k (onSubspace U S))
      (b : integralRelativeCohomology k (onSubspace V S)),
      homologyMap (leftRestriction S U V) k a = homologyMap (rightRestriction S U V) k b →
      ∃ x : integralRelativeCohomology k S,
        homologyMap (restriction S U) k x = a ∧ homologyMap (restriction S V) k x = b := by
  intro S U V
  have hU : IsOpen U := hA.preimage (FiberBundle.continuous_proj ℂ (Line (X := X) n))
  have hV : IsOpen V := hB.preimage (FiberBundle.continuous_proj ℂ (Line (X := X) n))
  have hc : U ∪ V=univ := by
    ext p
    change (p.proj ∈ A ∨ p.proj ∈ B) ↔ True
    have hp : p.proj ∈ A ∪ B := hcover.symm ▸ mem_univ p.proj
    exact iff_true_intro hp
  intro k a b hab
  exact IntegralRelativeClassGluing.glue S U V hU hV hc k a b hab

end IndexTheory.Index.OrbitLineClassGluing
#lint- only unusedArguments simpNF checkType synTaut
