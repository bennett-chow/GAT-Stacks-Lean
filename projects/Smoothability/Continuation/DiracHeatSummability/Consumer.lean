import Continuation.DiracHeatSummability.All
import Continuation.DiracHeat.Semigroup

/-! Summable basis images for the same original named chiral heat operators. -/
noncomputable section
open Bundle Set MeasureTheory IndexTheory.Index
open DifferentialGeometry.Integral.Measure
open scoped NNReal Manifold ContDiff Topology IndexTheory.Index.ComplexSmoothSections
namespace Smoothability.SpinSpinCCompatibility
attribute [local instance] energyResolventCompatibility_positive_norm
  energyResolventCompatibility_positive_inner energyResolventCompatibility_positive_real
  energyResolventCompatibility_negative_norm energyResolventCompatibility_negative_inner
  energyResolventCompatibility_negative_real
attribute [local instance] H1Compatibility_local_1 H1Compatibility_local_2
  H1Compatibility_local_3 H1Compatibility_local_4 H1Compatibility_local_5
  H1Compatibility_local_6 H1Compatibility_local_7 H1Compatibility_local_8
  H1Compatibility_local_9 H1Compatibility_local_10 H1Compatibility_local_11
  H1Compatibility_local_12 H1Compatibility_local_13 H1Compatibility_local_14
  H1Compatibility_local_15
variable {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] (s : TangentSpinLift I M)
private local instance nativeH3EvaluationBorel : MeasurableSpace M := borel M
private local instance nativeH3EvaluationBorelSpace : BorelSpace M := ⟨rfl⟩
open HermitianSectionH1
variable {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ s.smoothFrameLiftCover.cover (b j))
attribute [local instance] positiveEnergyH1Inner positiveEnergyL2Inner
  positiveEnergyTargetInner positiveEnergyH1Complete
  negativeEnergyH1Inner negativeEnergyL2Inner negativeEnergyTargetInner negativeEnergyH1Complete

local notation "Cₛ" => spinCCocycle s.smoothFrameLiftCover
local notation "V₊" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.positiveCore Cₛ)
local notation "V₋" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.negativeCore Cₛ)
local notation "W₊" => HermitianSectionH3.H3 (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ρ a b ha hb
local notation "W₋" => HermitianSectionH3.H3 (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ρ a b ha hb

/-- The original positive heat operator has summable norms on its actual complete
energy basis at each positive time. -/
example (t : ℝ≥0) (ht : 0 < t) :
    Summable (fun j : positiveDiracEnergyMode s ρ a b ha hb =>
      ‖positiveDiracHeat s ρ a b ha hb t (positiveDiracEnergyEigenbasis s ρ a b ha hb j)‖) := by
  have hs := positiveDiracHeat_summable s ρ a b ha hb (t := (t : ℝ)) (by exact_mod_cast ht)
  apply hs.congr
  intro j
  rw [positiveDiracHeat_apply_basis, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _),
    (positiveDiracEnergyEigenbasis s ρ a b ha hb).orthonormal.norm_eq_one, mul_one]
  congr 1
  ring

/-- The original negative heat operator has summable norms on its actual complete
energy basis at each positive time. -/
example (t : ℝ≥0) (ht : 0 < t) :
    Summable (fun j : negativeDiracEnergyMode s ρ a b ha hb =>
      ‖negativeDiracHeat s ρ a b ha hb t (negativeDiracEnergyEigenbasis s ρ a b ha hb j)‖) := by
  have hs := negativeDiracHeat_summable s ρ a b ha hb (t := (t : ℝ)) (by exact_mod_cast ht)
  apply hs.congr
  intro j
  rw [negativeDiracHeat_apply_basis, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _),
    (negativeDiracEnergyEigenbasis s ρ a b ha hb).orthonormal.norm_eq_one, mul_one]
  congr 1
  ring

end Smoothability.SpinSpinCCompatibility
