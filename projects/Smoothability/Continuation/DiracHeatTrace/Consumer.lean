import Continuation.DiracHeatTrace.All

/-! Trace consumers for composition of the same original heat semigroups. -/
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
private local instance energyHeatBorel : MeasurableSpace M := borel M
private local instance energyHeatBorelSpace : BorelSpace M := ⟨rfl⟩

open HermitianSectionH1
variable {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ s.smoothFrameLiftCover.cover (b j))

local notation "L₊" => Spin4.PositiveL2Space (spinCCocycle s.smoothFrameLiftCover) s.metric
local notation "L₋" => Spin4.NegativeL2Space (spinCCocycle s.smoothFrameLiftCover) s.metric
attribute [local instance] positiveEnergyL2Inner negativeEnergyL2Inner

/-- Composition with another nonnegative heat time has the exact summed-time
trace in any complex Hilbert basis of the original positive L2 space. -/
example {κ : Type*} (e : HilbertBasis κ ℂ L₊) (t u : ℝ≥0) (ht : 0 < t) :
    HasSum (fun j => inner ℂ (e j) (positiveDiracHeat s ρ a b ha hb t
      (positiveDiracHeat s ρ a b ha hb u (e j))))
      ((∑' j, Real.exp (-positiveDiracEnergyRate s ρ a b ha hb j * (t + u)) : ℝ) : ℂ) := by
  have hsum := positiveDiracHeat_hasSum_diagonal s ρ a b ha hb e (t + u)
    (add_pos_of_pos_of_nonneg ht (show 0 ≤ u from zero_le))
  simpa only [positiveDiracHeat_add, ContinuousLinearMap.comp_apply, NNReal.coe_add] using hsum

/-- Composition with another nonnegative heat time has the exact summed-time
trace in any complex Hilbert basis of the original negative L2 space. -/
example {κ : Type*} (e : HilbertBasis κ ℂ L₋) (t u : ℝ≥0) (ht : 0 < t) :
    HasSum (fun j => inner ℂ (e j) (negativeDiracHeat s ρ a b ha hb t
      (negativeDiracHeat s ρ a b ha hb u (e j))))
      ((∑' j, Real.exp (-negativeDiracEnergyRate s ρ a b ha hb j * (t + u)) : ℝ) : ℂ) := by
  have hsum := negativeDiracHeat_hasSum_diagonal s ρ a b ha hb e (t + u)
    (add_pos_of_pos_of_nonneg ht (show 0 ≤ u from zero_le))
  simpa only [negativeDiracHeat_add, ContinuousLinearMap.comp_apply, NNReal.coe_add] using hsum

end Smoothability.SpinSpinCCompatibility
