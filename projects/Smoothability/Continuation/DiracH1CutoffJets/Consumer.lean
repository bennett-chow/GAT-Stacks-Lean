import Continuation.DiracH1CutoffJets.All

/-! Actual arbitrary-cutoff H1 value, derivative and weak-identity consumers. -/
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
private local instance cutoffJetsBorel : MeasurableSpace M := borel M
private local instance cutoffJetsBorelSpace : BorelSpace M := ⟨rfl⟩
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
variable (c d : M) (χ : C^∞⟮I, M; ℝ⟯)
  (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
  (hd : tsupport (χ : M → ℝ) ⊆ s.smoothFrameLiftCover.cover d)

example (ψ : Spin4.PositiveSmoothL2 Cₛ s.metric) :
    positiveNativeH1ChartValue s ρ a b ha hb c d χ hc hd
      (smoothEmbeddingH1 I s.metric ρ a b ha hb ψ) =
        smoothChartL2 I s.metric c d χ.contMDiff hc hd ψ :=
  positiveNativeH1ChartValue_smooth s ρ a b ha hb c d χ hc hd ψ

example (i : Fin (Module.finrank ℝ E4)) (ψ : Spin4.PositiveSmoothL2 Cₛ s.metric) :
    positiveNativeH1ChartDerivative s ρ a b ha hb c d χ hc hd i
      (smoothEmbeddingH1 I s.metric ρ a b ha hb ψ) =
        derivativeL2Linear I c d χ.contMDiff hc hd (EuclideanSpace.single i 1)
          (toSection I _ ψ) :=
  positiveNativeH1ChartDerivative_smooth s ρ a b ha hb c d χ hc hd i ψ

example (i : Fin (Module.finrank ℝ E4)) (u : H₊) :
    ∀ L : Spin4.positiveSpinors →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv i
      (fun y => L (positiveNativeH1ChartDerivative s ρ a b ha hb c d χ hc hd i u y))
      (fun y => L (positiveNativeH1ChartValue s ρ a b ha hb c d χ hc hd u y)) Set.univ :=
  positiveNativeH1ChartDerivative_hasWeakPartialDeriv s ρ a b ha hb c d χ hc hd i u

example (i : Fin (Module.finrank ℝ E4))
    (T : H₊ →L[ℂ] Lp Spin4.positiveSpinors 2 (volume : Measure EuStd))
    (hT : ∀ ψ : Spin4.PositiveSmoothL2 Cₛ s.metric,
      T (smoothEmbeddingH1 I s.metric ρ a b ha hb ψ) =
        derivativeL2Linear I c d χ.contMDiff hc hd (EuclideanSpace.single i 1)
          (toSection I _ ψ)) :
    T = positiveNativeH1ChartDerivative s ρ a b ha hb c d χ hc hd i :=
  positiveNativeH1ChartDerivative_unique s ρ a b ha hb c d χ hc hd i T hT

example (ψ : Spin4.NegativeSmoothL2 Cₛ s.metric) :
    negativeNativeH1ChartValue s ρ a b ha hb c d χ hc hd
      (smoothEmbeddingH1 I s.metric ρ a b ha hb ψ) =
        smoothChartL2 I s.metric c d χ.contMDiff hc hd ψ :=
  negativeNativeH1ChartValue_smooth s ρ a b ha hb c d χ hc hd ψ

example (i : Fin (Module.finrank ℝ E4)) (ψ : Spin4.NegativeSmoothL2 Cₛ s.metric) :
    negativeNativeH1ChartDerivative s ρ a b ha hb c d χ hc hd i
      (smoothEmbeddingH1 I s.metric ρ a b ha hb ψ) =
        derivativeL2Linear I c d χ.contMDiff hc hd (EuclideanSpace.single i 1)
          (toSection I _ ψ) :=
  negativeNativeH1ChartDerivative_smooth s ρ a b ha hb c d χ hc hd i ψ

example (i : Fin (Module.finrank ℝ E4)) (u : H₋) :
    ∀ L : Spin4.negativeSpinors →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv i
      (fun y => L (negativeNativeH1ChartDerivative s ρ a b ha hb c d χ hc hd i u y))
      (fun y => L (negativeNativeH1ChartValue s ρ a b ha hb c d χ hc hd u y)) Set.univ :=
  negativeNativeH1ChartDerivative_hasWeakPartialDeriv s ρ a b ha hb c d χ hc hd i u

example (i : Fin (Module.finrank ℝ E4))
    (T : H₋ →L[ℂ] Lp Spin4.negativeSpinors 2 (volume : Measure EuStd))
    (hT : ∀ ψ : Spin4.NegativeSmoothL2 Cₛ s.metric,
      T (smoothEmbeddingH1 I s.metric ρ a b ha hb ψ) =
        derivativeL2Linear I c d χ.contMDiff hc hd (EuclideanSpace.single i 1)
          (toSection I _ ψ)) :
    T = negativeNativeH1ChartDerivative s ρ a b ha hb c d χ hc hd i :=
  negativeNativeH1ChartDerivative_unique s ρ a b ha hb c d χ hc hd i T hT

end Smoothability.SpinSpinCCompatibility
