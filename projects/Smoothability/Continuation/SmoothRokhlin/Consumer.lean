import Continuation.SmoothRokhlin.All

/-! The original even form of signature eight in either orientation obstructs smoothing. -/
noncomputable section
open DifferentialGeometry.Topology IndexTheory.Donaldson Smoothability
open scoped Manifold ContDiff
variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace Model4 M] [SimplyConnectedSpace M]

example (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u)
    (he : ∀ a : IntegralH2 M, Even (intersectionForm u a a))
    (hσ : intersectionSignature u hu = 8 ∨ intersectionSignature u hu = -8) :
    ¬Smoothable (𝓡 4) M := by
  intro hs
  have h := sixteen_dvd_intersectionSignature_of_smoothable_of_even hs u hu he
  omega
