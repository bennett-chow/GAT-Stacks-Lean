import Continuation.DiracHeatCompact.All

/-! Standalone consumers: compactness of the existing actual chiral heat operators. -/

noncomputable section
open Bundle Set IndexTheory.Index
open scoped Manifold ContDiff NNReal
namespace Smoothability.SpinSpinCCompatibility
attribute [local instance] energyResolventCompatibility_positive_norm
  energyResolventCompatibility_positive_inner energyResolventCompatibility_positive_real
  energyResolventCompatibility_negative_norm energyResolventCompatibility_negative_inner
  energyResolventCompatibility_negative_real
variable {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] (s : TangentSpinLift I M)
private local instance compactEnergyHeatBorel : MeasurableSpace M := borel M
private local instance compactEnergyHeatBorelSpace : BorelSpace M := ⟨rfl⟩

open HermitianSectionH1
variable {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ s.smoothFrameLiftCover.cover (b j))

example (t : ℝ≥0) (ht : 0 < t) :
    IsCompactOperator (positiveDiracHeat s ρ a b ha hb t) :=
  positiveDiracHeat_isCompactOperator s ρ a b ha hb t ht

example (t : ℝ≥0) (ht : 0 < t) :
    IsCompactOperator (negativeDiracHeat s ρ a b ha hb t) :=
  negativeDiracHeat_isCompactOperator s ρ a b ha hb t ht

end Smoothability.SpinSpinCCompatibility
