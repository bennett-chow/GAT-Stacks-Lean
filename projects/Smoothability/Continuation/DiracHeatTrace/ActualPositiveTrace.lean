import Continuation.DiracHeatTrace.HeatTrace
import Continuation.DiracHeatSummability.ActualPositiveSummability
import Continuation.DiracHeat.Semigroup

/-! Absolute diagonal trace of the same original positive heat operator in any Hilbert basis. -/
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
attribute [local instance] positiveEnergyL2Inner

/-- The complex diagonal of actual positive heat sums to its original spectral
heat sum in every complex Hilbert basis. -/
theorem positiveDiracHeat_hasSum_diagonal {κ : Type*} (e : HilbertBasis κ ℂ L₊)
    (t : ℝ≥0) (ht : 0 < t) :
    HasSum (fun j => inner ℂ (e j) (positiveDiracHeat s ρ a b ha hb t (e j)))
      ((∑' j, Real.exp (-positiveDiracEnergyRate s ρ a b ha hb j * t) : ℝ) : ℂ) := by
  apply HilbertBasis.spectralHeat_hasSum_diagonal
    (positiveDiracEnergyEigenbasis s ρ a b ha hb) e
    (positiveDiracEnergyRate s ρ a b ha hb) (positiveDiracEnergyRate_nonneg s ρ a b ha hb) t
  have hs := positiveDiracHeat_summable s ρ a b ha hb (t := (t : ℝ)) (by exact_mod_cast ht)
  exact hs.congr (fun j => by congr 1; ring)

/-- The same actual complex diagonal is absolutely summable in every basis. -/
theorem positiveDiracHeat_summable_norm_diagonal {κ : Type*} (e : HilbertBasis κ ℂ L₊)
    (t : ℝ≥0) (ht : 0 < t) :
    Summable (fun j => ‖inner ℂ (e j) (positiveDiracHeat s ρ a b ha hb t (e j))‖) :=
  (positiveDiracHeat_hasSum_diagonal s ρ a b ha hb e t ht).summable.norm

/-- Changing the complex Hilbert basis preserves the actual positive heat trace. -/
theorem positiveDiracHeat_diagonal_basis_independent {κ η : Type*}
    (e : HilbertBasis κ ℂ L₊) (f : HilbertBasis η ℂ L₊) (t : ℝ≥0) (ht : 0 < t) :
    (∑' j, inner ℂ (e j) (positiveDiracHeat s ρ a b ha hb t (e j))) =
      ∑' j, inner ℂ (f j) (positiveDiracHeat s ρ a b ha hb t (f j)) :=
  (positiveDiracHeat_hasSum_diagonal s ρ a b ha hb e t ht).tsum_eq.trans
    (positiveDiracHeat_hasSum_diagonal s ρ a b ha hb f t ht).tsum_eq.symm

end Smoothability.SpinSpinCCompatibility
