import Continuation.SignatureEighthParity.All

/-! A nonzero divided-signature bit obstructs smoothing on any homeomorphic space. -/
noncomputable section
open DifferentialGeometry.Topology IndexTheory.Donaldson
open scoped Manifold ContDiff
namespace Smoothability
variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace Model4 M] [SimplyConnectedSpace M]


example {N : Type} [TopologicalSpace N] (e : M ≃ₜ N) (u : integralSingularHomology 4 M)
    (hu : IsFundamentalClass4 u) (he : ∀ a : IntegralH2 M, Even (intersectionForm u a a))
    (hbit : ((intersectionSignature u hu / 8 : ℤ) : ZMod 2) ≠ 0) :
    ¬Smoothable (𝓡 4) N := fun hs => hbit
      (intersectionSignature_eighth_modTwo_zero_of_smoothable
        ((smoothable_homeomorph_iff e).mpr hs) u hu he)

end Smoothability
