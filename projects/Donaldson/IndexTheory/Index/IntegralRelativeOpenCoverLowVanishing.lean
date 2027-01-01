import IndexTheory.Index.CochainPairZeroUniqueness
import IndexTheory.Index.IntegralRelativeClassUniqueness
import Mathlib.Tactic.Linter

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.IntegralRelativeOpenCoverLowVanishing
open CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology Set HomologicalComplex
open IntegralRelativeMayerVietoris IntegralRelativeMayerVietorisTerms
open RelativeMayerVietorisRestrictionMaps
universe u
variable {X : Type u} [TopologicalSpace X]

/-- Exact original degree-zero restriction detection, without a nonexistent
negative-degree premise. -/
theorem unique_zero (S A B : Set X) (hA : IsOpen A) (hB : IsOpen B)
    (hcover : A ∪ B = univ) (x y : integralRelativeCohomology 0 S)
    (hAx : homologyMap (restriction S A) 0 x = homologyMap (restriction S A) 0 y)
    (hBx : homologyMap (restriction S B) 0 x = homologyMap (restriction S B) 0 y) : x = y := by
  let : QuasiIso (comparison S A B) := comparison_quasiIso S A B hA hB hcover
  exact CochainPairZeroUniqueness.unique_zero (sequence S A B) (shortExact S A B)
    (comparison S A B) (middleIso S A B) (restriction S A) (restriction S B)
    (comparison_left S A B) (comparison_right S A B) x y hAx hBx

/-- Actual Mayer–Vietoris propagates low-degree vanishing across a two-set
open cover. The overlap needs H⁰ vanishing; no H¹ vanishing on the overlap
is hidden in this finite-assembly step. -/
theorem zero_and_one (S A B : Set X) (hA : IsOpen A) (hB : IsOpen B)
    (hcover : A ∪ B = univ)
    (hA0 : Subsingleton (integralRelativeCohomology 0 (onSubspace A S)))
    (hB0 : Subsingleton (integralRelativeCohomology 0 (onSubspace B S)))
    (hI0 : Subsingleton (integralRelativeCohomology 0 (onSubspace (A ∩ B) S)))
    (hA1 : Subsingleton (integralRelativeCohomology 1 (onSubspace A S)))
    (hB1 : Subsingleton (integralRelativeCohomology 1 (onSubspace B S))) :
    Subsingleton (integralRelativeCohomology 0 S) ∧
      Subsingleton (integralRelativeCohomology 1 S) := by
  constructor
  · exact ⟨fun x y => unique_zero S A B hA hB hcover x y (hA0.elim _ _) (hB0.elim _ _)⟩
  · let := hI0
    exact ⟨fun x y => IntegralRelativeClassUniqueness.unique S A B hA hB hcover 0
      (ModuleCat.isZero_of_subsingleton _) x y (hA1.elim _ _) (hB1.elim _ _)⟩

end IndexTheory.Index.IntegralRelativeOpenCoverLowVanishing
#lint- only unusedArguments simpNF checkType synTaut
