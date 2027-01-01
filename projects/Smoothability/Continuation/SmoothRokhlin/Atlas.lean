import Continuation.SmoothRokhlin.Index
import Smoothability.External.ElevenEighthsContract

/-! Smooth signature divisibility and numerical necessity for the original topological space. -/
noncomputable section
open DifferentialGeometry.Topology IndexTheory.Donaldson
open scoped Manifold ContDiff
namespace Smoothability
variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [cs₀ : ChartedSpace Model4 M] [SimplyConnectedSpace M]

/-- Any smoothing of the given topology forces Rokhlin divisibility for its original
even integral cup form and any original fundamental class. -/
theorem sixteen_dvd_intersectionSignature_of_smoothable_of_even
    (hs : Smoothable (𝓡 4) M) (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u)
    (he : ∀ a : IntegralH2 M, Even (intersectionForm u a a)) :
    (16 : ℤ) ∣ intersectionSignature u hu := by
  obtain ⟨cs, hcs⟩ := hs
  have hsig := intersectionSignature_eq_of_chartedSpace cs₀ cs u hu
  let : ChartedSpace Model4 M := cs
  let : IsManifold (𝓡 4) ∞ M := hcs
  obtain ⟨s⟩ := nonempty_tangentSpinLift_of_even u hu he
  rw [hsig]
  exact sixteen_dvd_intersectionSignature_of_tangentSpinLift s u hu

/-- Under the actual tangent-Spin 11/8 conjecture, the smooth even numerical counts
include the case of zero signature and rank zero. -/
theorem even_intersection_counts_of_smoothable (hX3 : actualSpinElevenEighthsStatement)
    (hs : Smoothable (𝓡 4) M) (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u)
    (he : ∀ a : IntegralH2 M, Even (intersectionForm u a a)) :
    ∃ n r : ℕ, (intersectionSignature u hu).natAbs = 16 * n ∧
      Module.finrank ℤ (IntegralH2 M) = 22 * n + 2 * r :=
  (intersection_eleven_eighths_iff_exists_counts u hu
    (sixteen_dvd_intersectionSignature_of_smoothable_of_even hs u hu he)).mp
    (hX3.bound_of_smoothable_of_even hs u hu he)

end Smoothability
