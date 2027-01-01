import Continuation.AdmissibleIntersectionForms.Converse
import Smoothability.External.DonaldsonContract

/-! The integral block list on the original singular cup form, with the empty form included. -/
noncomputable section
open DifferentialGeometry.Topology IndexTheory.Donaldson LinearMap.BilinForm
open TauCeti.IntegralLattice
open scoped Manifold ContDiff
namespace Smoothability
variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace Model4 M] [SimplyConnectedSpace M]

/-- The forms in the list have either p+q positive rank with diagonal signs or an even
number of signed E₈ blocks and at least three hyperbolic planes per pair of E₈ blocks. -/
def HasAdmissibleIntersectionForm (u : integralSingularHomology 4 M) : Prop :=
  (∃ p q : ℕ, 0 < p + q ∧ Nonempty ((intersectionForm u).IsometryEquiv
    (integralSignedDiagonal p q))) ∨
    ∃ ε : ℤ, IsUnit ε ∧ ∃ n r : ℕ, Nonempty ((intersectionForm u).IsometryEquiv
      (e8HyperbolicLattice ε (2 * n) (3 * n + r)).integralForm)

/-- The explicit integral form list is equivalent to the three numerical conditions on
the original cup form. The statement applies before a smooth atlas has been chosen. -/
theorem hasAdmissibleIntersectionForm_iff (u : integralSingularHomology 4 M)
    (hu : IsFundamentalClass4 u) :
    HasAdmissibleIntersectionForm u ↔
      (IsDefinite (intersectionForm u) → IsSignedStandard (intersectionForm u)) ∧
      ((∀ a : IntegralH2 M, Even (intersectionForm u a a)) →
        (16 : ℤ) ∣ intersectionSignature u hu ∧
        11 * |intersectionSignature u hu| ≤ 8 * (Module.finrank ℤ (IntegralH2 M) : ℤ)) := by
  constructor
  · rintro (⟨p, q, hp, ⟨e⟩⟩ | ⟨ε, hε, n, r, ⟨e⟩⟩)
    · obtain ⟨hd, ho⟩ := signedDiagonal_conditions u hp e
      exact ⟨hd, fun he => (ho he).elim⟩
    · obtain ⟨hd, h⟩ := evenBlock_conditions u hu hε n r e
      exact ⟨hd, fun _ => h⟩
  · rintro ⟨hd, h⟩
    by_cases he : ∀ a : IntegralH2 M, Even (intersectionForm u a a)
    · exact Or.inr (intersectionForm_even_eight_hyperbolic_presentation u hu he hd
        (h he).1 (h he).2)
    · exact Or.inl (intersectionForm_signedDiagonal_of_odd u hu he hd)

/-- Donaldson diagonalization and the tangent-Spin 11/8 conjecture force the listed
integral forms on every smoothing of the given topology, in either orientation. -/
theorem hasAdmissibleIntersectionForm_of_smoothable
    (hX2 : DonaldsonDiagonalization) (hX3 : actualSpinElevenEighthsStatement)
    (hs : Smoothable (𝓡 4) M) (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u) :
    HasAdmissibleIntersectionForm u :=
  (hasAdmissibleIntersectionForm_iff u hu).mpr
    ⟨hX2.isSignedStandard_of_smoothable hs u hu, fun he =>
      ⟨sixteen_dvd_intersectionSignature_of_smoothable_of_even hs u hu he,
        hX3.bound_of_smoothable_of_even hs u hu he⟩⟩

end Smoothability
