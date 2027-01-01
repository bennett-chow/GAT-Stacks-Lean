import Continuation.DiracH3Resolvent.All
import Continuation.DiracH3Operator.ActualH3Dirac

/-! Nonzero inputs and actual completed Dirac consumers for both original squared resolvents. -/
noncomputable section
namespace Smoothability.DiracH3Resolvent

private theorem square_lift_injective {X Z : Type*}
    (Q : X → Z) (J : Z → X) (B : X → X)
    (hs : ∀ x, J (Q x) = B (B x)) (hB : Function.Injective B) : Function.Injective Q := by
  intro x y h
  apply hB
  apply hB
  exact (hs x).symm.trans ((congrArg J h).trans (hs y))

end Smoothability.DiracH3Resolvent

open Bundle Set IndexTheory.Index
open scoped Manifold ContDiff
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
private local instance energySquareH3Borel : MeasurableSpace M := borel M
private local instance energySquareH3BorelSpace : BorelSpace M := ⟨rfl⟩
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
local notation "H₊" => H1 (F := Spin4.positiveSpinors) (V := V₊) I s.metric ρ a b ha hb
local notation "H₋" => H1 (F := Spin4.negativeSpinors) (V := V₋) I s.metric ρ a b ha hb
local notation "L₊" => Spin4.PositiveL2Space Cₛ s.metric
local notation "L₋" => Spin4.NegativeL2Space Cₛ s.metric
local notation "Z₊" => HermitianSectionH2.H2 (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ρ a b ha hb
local notation "Z₋" => HermitianSectionH2.H2 (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ρ a b ha hb
local notation "i₊" => inclusion (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ρ a b ha hb
local notation "i₋" => inclusion (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ρ a b ha hb
local notation "W₊" => HermitianSectionH3.H3 (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ρ a b ha hb
local notation "W₋" => HermitianSectionH3.H3 (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ρ a b ha hb

/-- A nonzero original L2 input has a nonzero completed squared-resolvent image. -/
example (f : L₊) (hf : f ≠ 0) : positiveDiracEnergyResolventSqH3 s ρ a b ha hb f ≠ 0 := by
  have hi := DiracH3Resolvent.square_lift_injective
    (positiveDiracEnergyResolventSqH3 s ρ a b ha hb)
    (HermitianSectionH3.inclusion (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ρ a b ha hb)
    (positiveDiracEnergyResolvent s ρ a b ha hb)
    (fun x => DFunLike.congr_fun (positiveDiracEnergyResolventSqH3_inclusion s ρ a b ha hb) x)
    (positiveDiracEnergyResolvent_injective s ρ a b ha hb)
  intro hzero
  exact hf (hi (hzero.trans (positiveDiracEnergyResolventSqH3 s ρ a b ha hb).map_zero.symm))

/-- The actual completed Dirac on Q₃f projects to the already proved native H2 image. -/
example (f : L₊) :
    HermitianSectionH2.toH1 (F := Spin4.negativeSpinors) (V := V₋) I s.metric ρ a b ha hb
      (positiveNativeH3Dirac s ρ a b ha hb (positiveDiracEnergyResolventSqH3 s ρ a b ha hb f)) =
    positiveNativeH2Dirac s ρ a b ha hb
      (positiveDiracEnergyResolventH2 s ρ a b ha hb
        (positiveDiracEnergyResolvent s ρ a b ha hb f)) :=
  (positiveNativeH3Dirac_toH1 s ρ a b ha hb
    (positiveDiracEnergyResolventSqH3 s ρ a b ha hb f)).trans
    (congrArg (positiveNativeH2Dirac s ρ a b ha hb)
      (positiveDiracEnergyResolventSqH3_toH2 s ρ a b ha hb f))

/-- A nonzero original L2 input has a nonzero completed squared-resolvent image. -/
example (f : L₋) (hf : f ≠ 0) : negativeDiracEnergyResolventSqH3 s ρ a b ha hb f ≠ 0 := by
  have hi := DiracH3Resolvent.square_lift_injective
    (negativeDiracEnergyResolventSqH3 s ρ a b ha hb)
    (HermitianSectionH3.inclusion (F := Spin4.negativeSpinors) (V := V₋)
      I s.metric ρ a b ha hb)
    (negativeDiracEnergyResolvent s ρ a b ha hb)
    (fun x => DFunLike.congr_fun (negativeDiracEnergyResolventSqH3_inclusion s ρ a b ha hb) x)
    (negativeDiracEnergyResolvent_injective s ρ a b ha hb)
  intro hzero
  exact hf (hi (hzero.trans (negativeDiracEnergyResolventSqH3 s ρ a b ha hb).map_zero.symm))

/-- The actual completed Dirac on Q₃f projects to the already proved native H2 image. -/
example (f : L₋) :
    HermitianSectionH2.toH1 (F := Spin4.positiveSpinors) (V := V₊) I s.metric ρ a b ha hb
      (negativeNativeH3Dirac s ρ a b ha hb (negativeDiracEnergyResolventSqH3 s ρ a b ha hb f)) =
    negativeNativeH2Dirac s ρ a b ha hb
      (negativeDiracEnergyResolventH2 s ρ a b ha hb
        (negativeDiracEnergyResolvent s ρ a b ha hb f)) :=
  (negativeNativeH3Dirac_toH1 s ρ a b ha hb
    (negativeDiracEnergyResolventSqH3 s ρ a b ha hb f)).trans
    (congrArg (negativeNativeH2Dirac s ρ a b ha hb)
      (negativeDiracEnergyResolventSqH3_toH2 s ρ a b ha hb f))

end Smoothability.SpinSpinCCompatibility
