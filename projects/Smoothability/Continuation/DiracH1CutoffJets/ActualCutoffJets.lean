import Continuation.DiracH1CutoffJets.CompletedCutoffJetsGeneric
import Continuation.DiracFirstJetImage.ActualPositiveValueBound
import Continuation.DiracFirstJetImage.ActualNegativeValueBound
import Continuation.DiracSecondCoordinate.ActualCutoffBound
import Continuation.DiracSecondCoordinate.ActualNegativeCutoffBound

/-! Actual arbitrary-cutoff value and basis-derivative maps on the unchanged
original H1. Both are unique dense extensions of the literal smooth chart maps.
No assertion about the unported donor L2 chart map is made here. -/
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

private theorem positiveNativeH1ChartValue_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ψ : Spin4.PositiveSmoothL2 Cₛ s.metric,
      ‖smoothChartL2 I s.metric c d χ.contMDiff hc hd ψ‖ ≤
        K * ‖smoothEmbeddingH1 I s.metric ρ a b ha hb ψ‖ := by
  simpa only [smoothChartL2, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp] using
    exists_positiveArbitraryCutoffValue_H1_bound s ρ a b ha hb c d χ hc hd

/-- The unique bounded extension of the actual smooth cutoff coordinate value
from original H1 to the unchanged ordinary Euclidean L2 space. -/
def positiveNativeH1ChartValue : H₊ →L[ℂ] Lp Spin4.positiveSpinors 2 (volume : Measure EuStd) :=
  DiracH1CutoffJets.extension
    (S := Spin4.PositiveSmoothL2 Cₛ s.metric) (X := H₊)
    (W := Lp Spin4.positiveSpinors 2 (volume : Measure EuStd))
    (smoothEmbeddingH1 (F := Spin4.positiveSpinors) (V := V₊) I s.metric ρ a b ha hb)
    (smoothChartL2 I s.metric c d χ.contMDiff hc hd)

/-- This completed value has exactly the literal original smooth chart value. -/
theorem positiveNativeH1ChartValue_smooth (ψ : Spin4.PositiveSmoothL2 Cₛ s.metric) :
    positiveNativeH1ChartValue s ρ a b ha hb c d χ hc hd
      (smoothEmbeddingH1 I s.metric ρ a b ha hb ψ) =
        smoothChartL2 I s.metric c d χ.contMDiff hc hd ψ :=
  DiracH1CutoffJets.extension_smooth
    (S := Spin4.PositiveSmoothL2 Cₛ s.metric) (X := H₊)
    (W := Lp Spin4.positiveSpinors 2 (volume : Measure EuStd))
    (smoothEmbeddingH1 (F := Spin4.positiveSpinors) (V := V₊) I s.metric ρ a b ha hb)
    (smoothChartL2 I s.metric c d χ.contMDiff hc hd)
    (denseRange_smoothEmbeddingH1 I s.metric ρ a b ha hb)
    (positiveNativeH1ChartValue_bound s ρ a b ha hb c d χ hc hd) ψ

/-- Genuine smooth values determine the completed chart value uniquely. -/
theorem positiveNativeH1ChartValue_unique
    (T : H₊ →L[ℂ] Lp Spin4.positiveSpinors 2 (volume : Measure EuStd))
    (hT : ∀ ψ : Spin4.PositiveSmoothL2 Cₛ s.metric,
      T (smoothEmbeddingH1 I s.metric ρ a b ha hb ψ) =
        smoothChartL2 I s.metric c d χ.contMDiff hc hd ψ) :
    T = positiveNativeH1ChartValue s ρ a b ha hb c d χ hc hd :=
  DiracH1CutoffJets.extension_unique
    (S := Spin4.PositiveSmoothL2 Cₛ s.metric) (X := H₊)
    (W := Lp Spin4.positiveSpinors 2 (volume : Measure EuStd))
    (smoothEmbeddingH1 (F := Spin4.positiveSpinors) (V := V₊) I s.metric ρ a b ha hb)
    (smoothChartL2 I s.metric c d χ.contMDiff hc hd)
    (denseRange_smoothEmbeddingH1 I s.metric ρ a b ha hb)
    (positiveNativeH1ChartValue_bound s ρ a b ha hb c d χ hc hd) T hT

/-- The bounded actual basis derivative of the arbitrary cutoff coordinates,
extended from the same original smooth H1 embedding. -/
def positiveNativeH1ChartDerivative (i : Fin (Module.finrank ℝ E4)) :
    H₊ →L[ℂ] Lp Spin4.positiveSpinors 2 (volume : Measure EuStd) :=
  DiracH1CutoffJets.extension
    (S := Spin4.PositiveSmoothL2 Cₛ s.metric) (X := H₊)
    (W := Lp Spin4.positiveSpinors 2 (volume : Measure EuStd))
    (smoothEmbeddingH1 (F := Spin4.positiveSpinors) (V := V₊) I s.metric ρ a b ha hb)
    (derivativeL2Linear I c d χ.contMDiff hc hd (EuclideanSpace.single i 1))

/-- No derivative is changed on the original smooth carrier. -/
theorem positiveNativeH1ChartDerivative_smooth (i : Fin (Module.finrank ℝ E4))
    (ψ : Spin4.PositiveSmoothL2 Cₛ s.metric) :
    positiveNativeH1ChartDerivative s ρ a b ha hb c d χ hc hd i
      (smoothEmbeddingH1 I s.metric ρ a b ha hb ψ) =
        derivativeL2Linear I c d χ.contMDiff hc hd (EuclideanSpace.single i 1)
          (toSection I _ ψ) :=
  DiracH1CutoffJets.extension_smooth
    (S := Spin4.PositiveSmoothL2 Cₛ s.metric) (X := H₊)
    (W := Lp Spin4.positiveSpinors 2 (volume : Measure EuStd))
    (smoothEmbeddingH1 (F := Spin4.positiveSpinors) (V := V₊) I s.metric ρ a b ha hb)
    (derivativeL2Linear I c d χ.contMDiff hc hd (EuclideanSpace.single i 1))
    (denseRange_smoothEmbeddingH1 I s.metric ρ a b ha hb)
    (exists_positiveArbitraryCutoffDerivative_H1_bound s ρ a b ha hb c d χ hc hd
      (EuclideanSpace.single i 1) (by simp)) ψ

/-- The derivative is the unique bounded map with its genuine smooth restriction. -/
theorem positiveNativeH1ChartDerivative_unique (i : Fin (Module.finrank ℝ E4))
    (T : H₊ →L[ℂ] Lp Spin4.positiveSpinors 2 (volume : Measure EuStd))
    (hT : ∀ ψ : Spin4.PositiveSmoothL2 Cₛ s.metric,
      T (smoothEmbeddingH1 I s.metric ρ a b ha hb ψ) =
        derivativeL2Linear I c d χ.contMDiff hc hd (EuclideanSpace.single i 1)
          (toSection I _ ψ)) :
    T = positiveNativeH1ChartDerivative s ρ a b ha hb c d χ hc hd i :=
  DiracH1CutoffJets.extension_unique
    (S := Spin4.PositiveSmoothL2 Cₛ s.metric) (X := H₊)
    (W := Lp Spin4.positiveSpinors 2 (volume : Measure EuStd))
    (smoothEmbeddingH1 (F := Spin4.positiveSpinors) (V := V₊) I s.metric ρ a b ha hb)
    (derivativeL2Linear I c d χ.contMDiff hc hd (EuclideanSpace.single i 1))
    (denseRange_smoothEmbeddingH1 I s.metric ρ a b ha hb)
    (exists_positiveArbitraryCutoffDerivative_H1_bound s ρ a b ha hb c d χ hc hd
      (EuclideanSpace.single i 1) (by simp)) T hT

/-- The completed actual derivative satisfies every scalar weak-partial
identity for the same completed actual chart value. -/
theorem positiveNativeH1ChartDerivative_hasWeakPartialDeriv
    (i : Fin (Module.finrank ℝ E4)) (u : H₊) :
    ∀ L : Spin4.positiveSpinors →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv i
      (fun y => L (positiveNativeH1ChartDerivative s ρ a b ha hb c d χ hc hd i u y))
      (fun y => L (positiveNativeH1ChartValue s ρ a b ha hb c d χ hc hd u y)) Set.univ := by
  exact DiracH1CutoffJets.weak_partial_of_dense_extensions
    (S := Spin4.PositiveSmoothL2 Cₛ s.metric) (X := H₊)
    (F := Spin4.positiveSpinors) (d := Module.finrank ℝ E4)
    i (smoothEmbeddingH1 (F := Spin4.positiveSpinors) (V := V₊) I s.metric ρ a b ha hb)
    (denseRange_smoothEmbeddingH1 I s.metric ρ a b ha hb)
    (fun ψ => chartCoordinatesLinear I c d χ (toSection I _ ψ))
    (fun ψ =>
      (chartCoordinates_contDiff I c d χ.contMDiff hc hd (toSection I _ ψ)).of_le (by simp))
    (fun ψ => chartCoordinates_memLp I c d χ.contMDiff hc hd (toSection I _ ψ))
    (fun ψ => chartCoordinates_fderiv_memLp I c d χ.contMDiff hc hd
      (toSection I _ ψ) (EuclideanSpace.single i 1))
    (positiveNativeH1ChartValue s ρ a b ha hb c d χ hc hd)
    (positiveNativeH1ChartDerivative s ρ a b ha hb c d χ hc hd i)
    (fun ψ => positiveNativeH1ChartValue_smooth s ρ a b ha hb c d χ hc hd ψ)
    (fun ψ => positiveNativeH1ChartDerivative_smooth s ρ a b ha hb c d χ hc hd i ψ) u

private theorem negativeNativeH1ChartValue_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ψ : Spin4.NegativeSmoothL2 Cₛ s.metric,
      ‖smoothChartL2 I s.metric c d χ.contMDiff hc hd ψ‖ ≤
        K * ‖smoothEmbeddingH1 I s.metric ρ a b ha hb ψ‖ := by
  simpa only [smoothChartL2, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp] using
    exists_negativeArbitraryCutoffValue_H1_bound s ρ a b ha hb c d χ hc hd

/-- The unique bounded extension of the actual smooth cutoff coordinate value
from original H1 to the unchanged ordinary Euclidean L2 space. -/
def negativeNativeH1ChartValue : H₋ →L[ℂ] Lp Spin4.negativeSpinors 2 (volume : Measure EuStd) :=
  DiracH1CutoffJets.extension
    (S := Spin4.NegativeSmoothL2 Cₛ s.metric) (X := H₋)
    (W := Lp Spin4.negativeSpinors 2 (volume : Measure EuStd))
    (smoothEmbeddingH1 (F := Spin4.negativeSpinors) (V := V₋) I s.metric ρ a b ha hb)
    (smoothChartL2 I s.metric c d χ.contMDiff hc hd)

/-- This completed value has exactly the literal original smooth chart value. -/
theorem negativeNativeH1ChartValue_smooth (ψ : Spin4.NegativeSmoothL2 Cₛ s.metric) :
    negativeNativeH1ChartValue s ρ a b ha hb c d χ hc hd
      (smoothEmbeddingH1 I s.metric ρ a b ha hb ψ) =
        smoothChartL2 I s.metric c d χ.contMDiff hc hd ψ :=
  DiracH1CutoffJets.extension_smooth
    (S := Spin4.NegativeSmoothL2 Cₛ s.metric) (X := H₋)
    (W := Lp Spin4.negativeSpinors 2 (volume : Measure EuStd))
    (smoothEmbeddingH1 (F := Spin4.negativeSpinors) (V := V₋) I s.metric ρ a b ha hb)
    (smoothChartL2 I s.metric c d χ.contMDiff hc hd)
    (denseRange_smoothEmbeddingH1 I s.metric ρ a b ha hb)
    (negativeNativeH1ChartValue_bound s ρ a b ha hb c d χ hc hd) ψ

/-- Genuine smooth values determine the completed chart value uniquely. -/
theorem negativeNativeH1ChartValue_unique
    (T : H₋ →L[ℂ] Lp Spin4.negativeSpinors 2 (volume : Measure EuStd))
    (hT : ∀ ψ : Spin4.NegativeSmoothL2 Cₛ s.metric,
      T (smoothEmbeddingH1 I s.metric ρ a b ha hb ψ) =
        smoothChartL2 I s.metric c d χ.contMDiff hc hd ψ) :
    T = negativeNativeH1ChartValue s ρ a b ha hb c d χ hc hd :=
  DiracH1CutoffJets.extension_unique
    (S := Spin4.NegativeSmoothL2 Cₛ s.metric) (X := H₋)
    (W := Lp Spin4.negativeSpinors 2 (volume : Measure EuStd))
    (smoothEmbeddingH1 (F := Spin4.negativeSpinors) (V := V₋) I s.metric ρ a b ha hb)
    (smoothChartL2 I s.metric c d χ.contMDiff hc hd)
    (denseRange_smoothEmbeddingH1 I s.metric ρ a b ha hb)
    (negativeNativeH1ChartValue_bound s ρ a b ha hb c d χ hc hd) T hT

/-- The bounded actual basis derivative of the arbitrary cutoff coordinates,
extended from the same original smooth H1 embedding. -/
def negativeNativeH1ChartDerivative (i : Fin (Module.finrank ℝ E4)) :
    H₋ →L[ℂ] Lp Spin4.negativeSpinors 2 (volume : Measure EuStd) :=
  DiracH1CutoffJets.extension
    (S := Spin4.NegativeSmoothL2 Cₛ s.metric) (X := H₋)
    (W := Lp Spin4.negativeSpinors 2 (volume : Measure EuStd))
    (smoothEmbeddingH1 (F := Spin4.negativeSpinors) (V := V₋) I s.metric ρ a b ha hb)
    (derivativeL2Linear I c d χ.contMDiff hc hd (EuclideanSpace.single i 1))

/-- No derivative is changed on the original smooth carrier. -/
theorem negativeNativeH1ChartDerivative_smooth (i : Fin (Module.finrank ℝ E4))
    (ψ : Spin4.NegativeSmoothL2 Cₛ s.metric) :
    negativeNativeH1ChartDerivative s ρ a b ha hb c d χ hc hd i
      (smoothEmbeddingH1 I s.metric ρ a b ha hb ψ) =
        derivativeL2Linear I c d χ.contMDiff hc hd (EuclideanSpace.single i 1)
          (toSection I _ ψ) :=
  DiracH1CutoffJets.extension_smooth
    (S := Spin4.NegativeSmoothL2 Cₛ s.metric) (X := H₋)
    (W := Lp Spin4.negativeSpinors 2 (volume : Measure EuStd))
    (smoothEmbeddingH1 (F := Spin4.negativeSpinors) (V := V₋) I s.metric ρ a b ha hb)
    (derivativeL2Linear I c d χ.contMDiff hc hd (EuclideanSpace.single i 1))
    (denseRange_smoothEmbeddingH1 I s.metric ρ a b ha hb)
    (exists_negativeArbitraryCutoffDerivative_H1_bound s ρ a b ha hb c d χ hc hd
      (EuclideanSpace.single i 1) (by simp)) ψ

/-- The derivative is the unique bounded map with its genuine smooth restriction. -/
theorem negativeNativeH1ChartDerivative_unique (i : Fin (Module.finrank ℝ E4))
    (T : H₋ →L[ℂ] Lp Spin4.negativeSpinors 2 (volume : Measure EuStd))
    (hT : ∀ ψ : Spin4.NegativeSmoothL2 Cₛ s.metric,
      T (smoothEmbeddingH1 I s.metric ρ a b ha hb ψ) =
        derivativeL2Linear I c d χ.contMDiff hc hd (EuclideanSpace.single i 1)
          (toSection I _ ψ)) :
    T = negativeNativeH1ChartDerivative s ρ a b ha hb c d χ hc hd i :=
  DiracH1CutoffJets.extension_unique
    (S := Spin4.NegativeSmoothL2 Cₛ s.metric) (X := H₋)
    (W := Lp Spin4.negativeSpinors 2 (volume : Measure EuStd))
    (smoothEmbeddingH1 (F := Spin4.negativeSpinors) (V := V₋) I s.metric ρ a b ha hb)
    (derivativeL2Linear I c d χ.contMDiff hc hd (EuclideanSpace.single i 1))
    (denseRange_smoothEmbeddingH1 I s.metric ρ a b ha hb)
    (exists_negativeArbitraryCutoffDerivative_H1_bound s ρ a b ha hb c d χ hc hd
      (EuclideanSpace.single i 1) (by simp)) T hT

/-- The completed actual derivative satisfies every scalar weak-partial
identity for the same completed actual chart value. -/
theorem negativeNativeH1ChartDerivative_hasWeakPartialDeriv
    (i : Fin (Module.finrank ℝ E4)) (u : H₋) :
    ∀ L : Spin4.negativeSpinors →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv i
      (fun y => L (negativeNativeH1ChartDerivative s ρ a b ha hb c d χ hc hd i u y))
      (fun y => L (negativeNativeH1ChartValue s ρ a b ha hb c d χ hc hd u y)) Set.univ := by
  exact DiracH1CutoffJets.weak_partial_of_dense_extensions
    (S := Spin4.NegativeSmoothL2 Cₛ s.metric) (X := H₋)
    (F := Spin4.negativeSpinors) (d := Module.finrank ℝ E4)
    i (smoothEmbeddingH1 (F := Spin4.negativeSpinors) (V := V₋) I s.metric ρ a b ha hb)
    (denseRange_smoothEmbeddingH1 I s.metric ρ a b ha hb)
    (fun ψ => chartCoordinatesLinear I c d χ (toSection I _ ψ))
    (fun ψ =>
      (chartCoordinates_contDiff I c d χ.contMDiff hc hd (toSection I _ ψ)).of_le (by simp))
    (fun ψ => chartCoordinates_memLp I c d χ.contMDiff hc hd (toSection I _ ψ))
    (fun ψ => chartCoordinates_fderiv_memLp I c d χ.contMDiff hc hd
      (toSection I _ ψ) (EuclideanSpace.single i 1))
    (negativeNativeH1ChartValue s ρ a b ha hb c d χ hc hd)
    (negativeNativeH1ChartDerivative s ρ a b ha hb c d χ hc hd i)
    (fun ψ => negativeNativeH1ChartValue_smooth s ρ a b ha hb c d χ hc hd ψ)
    (fun ψ => negativeNativeH1ChartDerivative_smooth s ρ a b ha hb c d χ hc hd i ψ) u

end Smoothability.SpinSpinCCompatibility
