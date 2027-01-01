import IndexTheory.Donaldson.IntersectionForm
import Mathlib.Analysis.InnerProductSpace.PiL2
import DifferentialGeometry.Topology.Homology.ManifoldCapDuality

/-!
# Exact geometric goals for Donaldson's theorem

Only the fundamental-class existence adapter below is proved. The three `Goal`
definitions are propositions. `DonaldsonGoal` is proved, as
`IndexTheory.Index.S02aAyush.donaldsonGoal`, with axioms `propext`,
`Classical.choice` and `Quot.sound`. No gauge model, arbitrary
intersection form, or perfect pairing is supplied as a hypothesis.
-/
namespace IndexTheory.Donaldson
noncomputable section
open scoped Manifold ContDiff
open DifferentialGeometry.Topology

/-- The boundaryless four-dimensional coordinate model. -/
abbrev Model4 := EuclideanSpace ℝ (Fin 4)

/-- The positive definite statement on actual singular cohomology. -/
def PositiveDonaldsonGoal : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace Model4 M] [IsManifold 𝓘(ℝ, Model4) ∞ M] [SimplyConnectedSpace M],
    ∀ u : integralSingularHomology 4 M,
      IsFundamentalClass4 u → PositiveDefinite (intersectionForm u) →
        IsStandard (intersectionForm u)

/-- The preferred negative definite statement for the SW proof. -/
def NegativeDonaldsonGoal : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace Model4 M] [IsManifold 𝓘(ℝ, Model4) ∞ M] [SimplyConnectedSpace M],
    ∀ u : integralSingularHomology 4 M,
      IsFundamentalClass4 u → PositiveDefinite (-intersectionForm u) →
        IsStandard (-intersectionForm u)

/-- Full simply connected definite theorem. This declaration states the goal; it is proved as
`IndexTheory.Index.S02aAyush.donaldsonGoal`. -/
def DonaldsonGoal : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace Model4 M] [IsManifold 𝓘(ℝ, Model4) ∞ M] [SimplyConnectedSpace M],
    ∀ u : integralSingularHomology 4 M,
      IsFundamentalClass4 u → IsDefinite (intersectionForm u) →
        IsSignedStandard (intersectionForm u)

/-- The fundamental-class predicate in the target is inhabited: a direct
specialization of upstream's geometric construction, not an extra axiom. -/
theorem exists_fundamentalClass4 (M : Type) [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace Model4 M]
    [IsManifold 𝓘(ℝ, Model4) ∞ M] [SimplyConnectedSpace M] :
    ∃ u : integralSingularHomology 4 M, IsFundamentalClass4 u := by
  have hdim : Module.finrank ℝ Model4 = 4 := finrank_euclideanSpace_fin
  have hf := exists_integralSingularHomology_generator_with_cap_bijections_of_simplyConnected
    (E := Model4) (M := M)
  rw [hdim] at hf
  obtain ⟨u, _, hlocal, _⟩ := hf
  exact ⟨u, hlocal⟩

/-- The two orientations of the exact target are equivalent. Conditional only:
this proves neither target, but makes the reduction fully checkable. -/
theorem positiveGoal_of_negativeGoal (h : NegativeDonaldsonGoal) : PositiveDonaldsonGoal := by
  intro M _ _ _ _ _ _ u hu hp
  have hn := h M (-u) (isFundamentalClass4_neg u hu)
  simpa using hn (by simpa using hp)

theorem donaldsonGoal_of_negativeGoal (h : NegativeDonaldsonGoal) : DonaldsonGoal := by
  intro M _ _ _ _ _ _ u hu hd
  rcases hd with hp | hn
  · exact Or.inl (positiveGoal_of_negativeGoal h M u hu hp)
  · exact Or.inr (h M u hu hn)

end
end IndexTheory.Donaldson
