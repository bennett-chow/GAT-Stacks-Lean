/- Selected original producer at IndexTheory 1e3d52bee7b706c1837b2b17510d2269b178a252.
Import and receiving API adaptations are recorded separately. -/

import Continuation.DeterminantThom.Donor.TrivialComplexLineLowVanishing
import Continuation.DeterminantThom.Donor.OrbitLineMayerVietoris

/-! # OrbitLineRestrictedChartLowVanishing
Original integral Thom producer dependency on the actual carriers. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.OrbitLineRestrictedChartLowVanishing
open CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology Set Topology Bundle
open OrbitPrincipalFiber OrbitAssociatedLine OrbitLineSmallPair OrbitLineMayerVietoris
open OrbitLineContractibleChart ComplexLocalThomClass IntegralRelativeMayerVietoris
variable {X : Type} [MulAction Circle X] [IsCancelSMul Circle X] [TopologicalSpace X]
  [FiberBundle Circle (Fiber (X := X))] [Bundle.IsPrincipalBundle (Fiber (X := X))]
  (n : ℤ) (e : Bundle.Trivialization Circle (π Circle (Fiber (X := X))))
  [MemTrivializationAtlas e] (U : Set (QuotientBase (X := X))) (hU : U ⊆ e.baseSet)

/-- Restrict the given actual native trivialization to any subset of its
base. This constructs a homeomorphism, without asserting atlas membership
for a newly invented restricted trivialization. -/
def restrictedHomeomorph : totalSet n U ≃ₜ U × ℂ :=
  (trivialization n e).preimageHomeomorph (s := U) hU

theorem restrictedHomeomorph_punctured (p : totalSet n U) :
    p ∈ onSubspace (totalSet n U) (puncturedTotal n) ↔
      restrictedHomeomorph n e U hU p ∈ puncturedProduct U := by
  have hc : (restrictedHomeomorph n e U hU p).2 =
      evaluation n p.val.proj (e.principalSection p.val.proj) p.val.snd :=
    congrArg Prod.snd ((trivialization n e).preimageHomeomorph_apply (s := U) hU p)
  change p.val.snd ≠ 0 ↔ (restrictedHomeomorph n e U hU p).2 ≠ 0
  rw [hc]
  exact (evaluation n p.val.proj (e.principalSection p.val.proj)).map_ne_zero_iff.symm

include e hU in
/-- Every restriction lying in one genuine chart has vanishing original
relative H⁰ and H¹, even when the restricted base is empty, disconnected or
noncontractible. In particular this handles whole two-chart overlaps. -/
theorem zero_and_one :
    Subsingleton (integralRelativeCohomology 0 (onSubspace (totalSet n U) (puncturedTotal n))) ∧
      Subsingleton (integralRelativeCohomology 1 (onSubspace (totalSet n U) (puncturedTotal
        n))) := by
  let E := restrictedHomeomorph n e U hU
  have hf : MapsTo (ContinuousMap.ofClass E)
      (onSubspace (totalSet n U) (puncturedTotal n)) (puncturedProduct U) :=
    fun p hp => (restrictedHomeomorph_punctured n e U hU p).mp hp
  have hg : MapsTo (ContinuousMap.ofClass E.symm) (puncturedProduct U)
      (onSubspace (totalSet n U) (puncturedTotal n)) := by
    intro p hp
    apply (restrictedHomeomorph_punctured n e U hU (E.symm p)).mpr
    change E (E.symm p) ∈ _
    rwa [E.apply_symm_apply]
  have h0 := (pairHomeomorph_bijective E _ _ hf hg 0).surjective
  have h1 := (pairHomeomorph_bijective E _ _ hf hg 1).surjective
  have hz := TrivialComplexLineLowVanishing.zero_and_one U
  constructor
  · let := hz.1
    exact h0.subsingleton
  · let := hz.2
    exact h1.subsingleton

end IndexTheory.Index.OrbitLineRestrictedChartLowVanishing
