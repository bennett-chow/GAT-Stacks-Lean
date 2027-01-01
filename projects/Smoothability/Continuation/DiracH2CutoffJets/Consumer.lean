import Continuation.DiracH2CutoffJets.All
import Continuation.DiracH2Resolvent.All

/-! Actual energy resolvent consumers, retaining its original H1 energy solution. -/
noncomputable section
open Bundle Set Filter MeasureTheory IndexTheory.Index
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart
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
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
variable {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] (s : TangentSpinLift I M)
private local instance secondJetsBorel : MeasurableSpace M := borel M
private local instance secondJetsBorelSpace : BorelSpace M := ⟨rfl⟩
open HermitianSectionL2 HermitianSectionH1 HermitianSectionChartL2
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
local notation "H₊" => HermitianSectionH1.H1 (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ρ a b ha hb
local notation "H₋" => HermitianSectionH1.H1 (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ρ a b ha hb
local notation "Z₊" => HermitianSectionH2.H2 (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ρ a b ha hb
local notation "Z₋" => HermitianSectionH2.H2 (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ρ a b ha hb
private local instance positiveH2NormedSpace : NormedSpace ℂ Z₊ :=
  Submodule.normedSpace (𝕜 := ℂ)
    (HermitianSectionH2.h2Submodule (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ρ a b ha hb)

private local instance negativeH2NormedSpace : NormedSpace ℂ Z₋ :=
  Submodule.normedSpace (𝕜 := ℂ)
    (HermitianSectionH2.h2Submodule (F := Spin4.negativeSpinors) (V := V₋)
      I s.metric ρ a b ha hb)

local notation "L₊" => Spin4.PositiveL2Space Cₛ s.metric
local notation "L₋" => Spin4.NegativeL2Space Cₛ s.metric
variable (c d : M) (χ : C^∞⟮I, M; ℝ⟯)
  (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
  (hd : tsupport (χ : M → ℝ) ⊆ s.smoothFrameLiftCover.cover d)

example (i k : Fin (Module.finrank ℝ E4)) (f : L₊) :
    ∀ L : Spin4.positiveSpinors →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv k
      (fun y => L (positiveNativeH2ChartSecondDerivative s ρ a b ha hb c d χ hc hd i k
        (positiveDiracEnergyResolventH2 s ρ a b ha hb f) y))
      (fun y => L (positiveNativeH1ChartDerivative s ρ a b ha hb c d χ hc hd i
        (positiveDiracEnergySolution s ρ a b ha hb f) y)) Set.univ := by
  have h := positiveNativeH2ChartSecondDerivative_hasWeakPartialDeriv
    s ρ a b ha hb c d χ hc hd i k (positiveDiracEnergyResolventH2 s ρ a b ha hb f)
  simpa only [positiveDiracEnergyResolventH2_toH1] using h

example (j : J) (i k : Fin (Module.finrank ℝ E4)) :
    (positiveNativeH2ChartSecondDerivative s ρ a b ha hb
      (a j) (b j) (ρ j) (ha j) (hb j) i k).comp
        (positiveDiracEnergyResolventH2 s ρ a b ha hb) =
    (HermitianSectionH2.secondJetCoordinate (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ρ a b ha hb j i k).comp
        (positiveDiracEnergyResolventH2 s ρ a b ha hb) :=
  congrArg (fun T => T.comp (positiveDiracEnergyResolventH2 s ρ a b ha hb))
    (positiveNativeH2ChartSecondDerivative_defining s ρ a b ha hb j i k)

example (i k : Fin (Module.finrank ℝ E4)) (f : L₋) :
    ∀ L : Spin4.negativeSpinors →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv k
      (fun y => L (negativeNativeH2ChartSecondDerivative s ρ a b ha hb c d χ hc hd i k
        (negativeDiracEnergyResolventH2 s ρ a b ha hb f) y))
      (fun y => L (negativeNativeH1ChartDerivative s ρ a b ha hb c d χ hc hd i
        (negativeDiracEnergySolution s ρ a b ha hb f) y)) Set.univ := by
  have h := negativeNativeH2ChartSecondDerivative_hasWeakPartialDeriv
    s ρ a b ha hb c d χ hc hd i k (negativeDiracEnergyResolventH2 s ρ a b ha hb f)
  simpa only [negativeDiracEnergyResolventH2_toH1] using h

example (j : J) (i k : Fin (Module.finrank ℝ E4)) :
    (negativeNativeH2ChartSecondDerivative s ρ a b ha hb
      (a j) (b j) (ρ j) (ha j) (hb j) i k).comp
        (negativeDiracEnergyResolventH2 s ρ a b ha hb) =
    (HermitianSectionH2.secondJetCoordinate (F := Spin4.negativeSpinors) (V := V₋)
      I s.metric ρ a b ha hb j i k).comp
        (negativeDiracEnergyResolventH2 s ρ a b ha hb) :=
  congrArg (fun T => T.comp (negativeDiracEnergyResolventH2 s ρ a b ha hb))
    (negativeNativeH2ChartSecondDerivative_defining s ρ a b ha hb j i k)

end Smoothability.SpinSpinCCompatibility
