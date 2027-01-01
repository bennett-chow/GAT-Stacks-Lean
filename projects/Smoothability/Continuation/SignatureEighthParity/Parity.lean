import Continuation.SmoothRokhlin.Atlas
import Smoothability.Topology.CharacteristicSignature
import Smoothability.Topology.OrientationIndependence

/-! The parity of the divided signature of the original even integral intersection form. -/
noncomputable section
open DifferentialGeometry.Topology IndexTheory.Donaldson
open scoped Manifold ContDiff
namespace Smoothability
variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace Model4 M] [SimplyConnectedSpace M]

/-- For an original even topological intersection form the eighth-signature bit
vanishes precisely when its signature is divisible by sixteen. -/
theorem intersectionSignature_eighth_modTwo_zero_iff
    (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u)
    (he : ∀ a : IntegralH2 M, Even (intersectionForm u a a)) :
    ((intersectionSignature u hu / 8 : ℤ) : ZMod 2) = 0 ↔
      (16 : ℤ) ∣ intersectionSignature u hu := by
  have h8 := eight_dvd_intersectionSignature_of_even u hu he
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  change 2 ∣ intersectionSignature u hu / 8 ↔ (16 : ℤ) ∣ intersectionSignature u hu
  omega

/-- Parity of the divided signature agrees for every fundamental orientation, including
on nonsmooth even manifolds. -/
theorem intersectionSignature_eighth_modTwo_independent
    (u v : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u) (hv : IsFundamentalClass4 v)
    (he : ∀ a : IntegralH2 M, Even (intersectionForm u a a)) :
    ((intersectionSignature v hv / 8 : ℤ) : ZMod 2) =
      ((intersectionSignature u hu / 8 : ℤ) : ZMod 2) := by
  rcases fundamentalClass4_eq_or_eq_neg u v hu hv with rfl | rfl
  · rfl
  have h8 := eight_dvd_intersectionSignature_of_even u hu he
  rw [intersectionSignature_neg u hu]
  have hneg : -intersectionSignature u hu / 8 = -(intersectionSignature u hu / 8) := by omega
  rw [hneg, Int.cast_neg, ZModModule.neg_eq_self]

/-- Transport along a homeomorphism preserves the bit with either choice of
fundamental class on the target. -/
theorem intersectionSignature_eighth_modTwo_homeomorph
    {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N] [ChartedSpace Model4 N]
    [SimplyConnectedSpace N] (e : M ≃ₜ N) (u : integralSingularHomology 4 M)
    (hu : IsFundamentalClass4 u) (v : integralSingularHomology 4 N) (hv : IsFundamentalClass4 v)
    (he : ∀ a : IntegralH2 M, Even (intersectionForm u a a)) :
    ((intersectionSignature v hv / 8 : ℤ) : ZMod 2) =
      ((intersectionSignature u hu / 8 : ℤ) : ZMod 2) := by
  have h := intersectionSignature_eighth_modTwo_independent u _ hu
    (isFundamentalClass4_map_homeomorph e.symm v hv) he
  rwa [intersectionSignature_homeomorph e.symm v hv] at h

/-- A smooth atlas on the given topology forces the eighth-signature bit of its
original even form to vanish. -/
theorem intersectionSignature_eighth_modTwo_zero_of_smoothable
    (hs : Smoothable (𝓡 4) M) (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u)
    (he : ∀ a : IntegralH2 M, Even (intersectionForm u a a)) :
    ((intersectionSignature u hu / 8 : ℤ) : ZMod 2) = 0 :=
  (intersectionSignature_eighth_modTwo_zero_iff u hu he).mpr
    (sixteen_dvd_intersectionSignature_of_smoothable_of_even hs u hu he)

end Smoothability
