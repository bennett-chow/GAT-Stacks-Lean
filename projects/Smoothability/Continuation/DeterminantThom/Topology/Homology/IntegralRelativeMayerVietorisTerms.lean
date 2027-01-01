/- Selected original producer at IndexTheory 1e3d52bee7b706c1837b2b17510d2269b178a252.
Import and receiving API adaptations are recorded separately. -/

import Continuation.DeterminantThom.Topology.Homology.IntegralRelativeMayerVietoris
import Continuation.DeterminantThom.Topology.Homology.IntegralDualBiproduct
import Continuation.DeterminantThom.Topology.Homology.IntegralDualRelativeIdentification
import Continuation.DeterminantThom.Topology.Homology.KernelBiproduct

/-! # IntegralRelativeMayerVietorisTerms
Original integral Thom producer dependency on the actual carriers. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.IntegralRelativeMayerVietorisTerms
open CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology Set
open IntegralSmallCochainComparison IntegralRelativeMayerVietoris
open IntegralDualRelativeIdentification
universe u
variable {X : Type u} [TopologicalSpace X]

/-- Exchange the two nested original subspace predicates, retaining the
same underlying point and its induced topology. -/
def subspaceSwap (S A : Set X) : onSubspace S A ≃ₜ onSubspace A S where
  toFun p := ⟨⟨p.val.val, p.property⟩, p.val.property⟩
  invFun p := ⟨⟨p.val.val, p.property⟩, p.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Exchange the original S/intersection nesting without changing points. -/
def intersectionSwap (S A B : Set X) :
    ↥(onSubspace S A ∩ onSubspace S B) ≃ₜ onSubspace (A ∩ B) S where
  toFun p := ⟨⟨p.val.val, ⟨p.property.1, p.property.2⟩⟩, p.val.property⟩
  invFun p := ⟨⟨p.val.val, p.property⟩, ⟨p.val.property.1, p.val.property.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Actual restriction from S ∩ A, represented inside S, to A. -/
def carrierMap (S A : Set X) : C(onSubspace S A, A) :=
  singularPairRestriction (singularSubspaceInclusion S) (show MapsTo
    (singularSubspaceInclusion S) (onSubspace S A) A from fun _ h => h)

/-- Its dual kernel is the literal original relative cochains on (A, A ∩ S). -/
def carrierKernelIso (S A : Set X) :
    kernel (dualMap (integralSingularChainMap (carrierMap S A))) ≅
      integralRelativeCochains (onSubspace A S) :=
  kernelPairIso (onSubspace A S) (carrierMap S A) (subspaceSwap S A) (fun _ => rfl)

/-- The overlap term of the constructed relative sequence is the literal
original relative cochain complex on (A ∩ B, (A ∩ B) ∩ S). -/
def overlapIso (S A B : Set X) :
    (sequence S A B).X₃ ≅ integralRelativeCochains (onSubspace (A ∩ B) S) :=
  (PreservesKernel.iso ShortComplex.π₃ (restrictionRow S A B)) ≪≫
    kernelPairIso (onSubspace (A ∩ B) S)
      (singularPairRestriction (singularSubspaceInclusion S)
        (show MapsTo (singularSubspaceInclusion S)
          (onSubspace S A ∩ onSubspace S B) (A ∩ B) from fun _ h => ⟨h.1, h.2⟩))
      (intersectionSwap S A B) (fun _ => rfl)

/-- Identify the genuine middle term, including the contravariant binary
sum and actual subspace inclusions, with the two literal relative complexes. -/
def middleIso (S A B : Set X) :
    (sequence S A B).X₂ ≅
      integralRelativeCochains (onSubspace A S) ⊞ integralRelativeCochains (onSubspace B S) := by
  let f := integralSingularChainMap (carrierMap S A)
  let g := integralSingularChainMap (carrierMap S B)
  refine (PreservesKernel.iso ShortComplex.π₂ (restrictionRow S A B)) ≪≫ ?_
  change kernel (dualMap (biprod.map f g)) ≅ _
  exact
    (kernel.mapIso (dualMap (biprod.map f g)) (biprod.map (dualMap f) (dualMap g))
      (IntegralDualBiproduct.iso (integralSingularChains A) (integralSingularChains B))
      (IntegralDualBiproduct.iso (integralSingularChains (onSubspace S A))
        (integralSingularChains (onSubspace S B))) (IntegralDualBiproduct.natural f g)) ≪≫
      (KernelBiproduct.iso (dualMap f) (dualMap g)) ≪≫
      biprod.mapIso (carrierKernelIso S A) (carrierKernelIso S B)

end IndexTheory.Index.IntegralRelativeMayerVietorisTerms
