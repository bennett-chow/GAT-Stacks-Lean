import Continuation.DiracH3Continuity.All
import Continuation.DiracHeatH3.All
import Continuation.DiracHeatKernel.All

/-! Continuity of actual heat outputs and normalized original energy modes. -/
noncomputable section
open Bundle Set MeasureTheory IndexTheory.Index
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology IndexTheory.Index.ComplexSmoothSections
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

private local instance positiveFiberComplete (x : M) : CompleteSpace (V₊ x) := by
  let : FiniteDimensional ℂ (V₊ x) :=
    VectorBundle.finiteDimensional ℂ Spin4.positiveSpinors V₊ x
  exact FiniteDimensional.complete ℂ (V₊ x)

private local instance negativeFiberComplete (x : M) : CompleteSpace (V₋ x) := by
  let : FiniteDimensional ℂ (V₋ x) :=
    VectorBundle.finiteDimensional ℂ Spin4.negativeSpinors V₋ x
  exact FiniteDimensional.complete ℂ (V₋ x)

/-- Actual positive-time heat outputs are continuous original bundle sections. -/
example (t : ℝ) (ht : 0 < t) (f : Spin4.PositiveL2Space Cₛ s.metric) :
    Continuous (fun x => TotalSpace.mk' Spin4.positiveSpinors x
      (positiveNativeH3Evaluation s ρ a b ha hb x
        (positiveDiracHeatH3 s ρ a b ha hb t ht f))) :=
  positiveNativeH3Evaluation_continuous s ρ a b ha hb
    (positiveDiracHeatH3 s ρ a b ha hb t ht f)

/-- The actual normalized energy-mode representatives are continuous sections. -/
example (j : positiveDiracEnergyMode s ρ a b ha hb) :
    Continuous (fun x => TotalSpace.mk' Spin4.positiveSpinors x
      (positiveDiracEnergyModeSection s ρ a b ha hb j x)) :=
  positiveNativeH3Evaluation_continuous s ρ a b ha hb
    (positiveDiracEnergyModeH3 s ρ a b ha hb j)

/-- Actual positive-time heat outputs are continuous original bundle sections. -/
example (t : ℝ) (ht : 0 < t) (f : Spin4.NegativeL2Space Cₛ s.metric) :
    Continuous (fun x => TotalSpace.mk' Spin4.negativeSpinors x
      (negativeNativeH3Evaluation s ρ a b ha hb x
        (negativeDiracHeatH3 s ρ a b ha hb t ht f))) :=
  negativeNativeH3Evaluation_continuous s ρ a b ha hb
    (negativeDiracHeatH3 s ρ a b ha hb t ht f)

/-- The actual normalized energy-mode representatives are continuous sections. -/
example (j : negativeDiracEnergyMode s ρ a b ha hb) :
    Continuous (fun x => TotalSpace.mk' Spin4.negativeSpinors x
      (negativeDiracEnergyModeSection s ρ a b ha hb j x)) :=
  negativeNativeH3Evaluation_continuous s ρ a b ha hb
    (negativeDiracEnergyModeH3 s ρ a b ha hb j)

end Smoothability.SpinSpinCCompatibility
