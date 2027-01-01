import Continuation.DiracH2CutoffJets.ActualH2SecondCoordinateBound
import Continuation.DiracH2Completion.H2Density
import Continuation.DiracH1CutoffJets.ActualCutoffJets

/-! Actual arbitrary-cutoff ordered second derivatives on the original H2.

Receiving dense-extension proofs reuse the produced smooth H2 bound. The target is the
unchanged Euclidean-volume Lp and the defining finite-partition coordinates are recovered
by their literal smooth law. Index order is inner i, then outer k; no symmetry is assumed.

-/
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

variable (c d : M) (χ : C^∞⟮I, M; ℝ⟯)
  (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
  (hd : tsupport (χ : M → ℝ) ⊆ s.smoothFrameLiftCover.cover d)

/-- The actual ordered second cutoff derivative, extended from the original smooth H2 image.
The first index i is the inner derivative; k is the outer derivative. -/
def positiveNativeH2ChartSecondDerivative (i k : Fin (Module.finrank ℝ E4)) :
    Z₊ →L[ℂ] Lp Spin4.positiveSpinors 2 (volume : Measure EuStd) :=
  DiracH1CutoffJets.extension
    (S := Spin4.PositiveSmoothL2 Cₛ s.metric) (X := Z₊)
    (W := Lp Spin4.positiveSpinors 2 (volume : Measure EuStd))
    (HermitianSectionH2.smoothEmbeddingH2 (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ρ a b ha hb)
    (HermitianSectionH2.secondDerivativeL2Linear I c d χ.contMDiff hc hd
      (EuclideanSpace.single i 1) (EuclideanSpace.single k 1))

/-- The completed ordered derivative retains its literal original smooth value. -/
theorem positiveNativeH2ChartSecondDerivative_smooth
    (i k : Fin (Module.finrank ℝ E4)) (ψ : Spin4.PositiveSmoothL2 Cₛ s.metric) :
    positiveNativeH2ChartSecondDerivative s ρ a b ha hb c d χ hc hd i k
      (HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb ψ) =
      HermitianSectionH2.secondDerivativeL2Linear I c d χ.contMDiff hc hd
        (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)
        (toSection I (riemannianVolumeMeasure I M s.metric) ψ) :=
  @DiracH1CutoffJets.extension_smooth
    (Spin4.PositiveSmoothL2 Cₛ s.metric) Z₊
    (Lp Spin4.positiveSpinors 2 (volume : Measure EuStd))
    _ _ _ (positiveH2NormedSpace s ρ a b ha hb) _ _ _
    (HermitianSectionH2.smoothEmbeddingH2 (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ρ a b ha hb)
    (HermitianSectionH2.secondDerivativeL2Linear I c d χ.contMDiff hc hd
      (EuclideanSpace.single i 1) (EuclideanSpace.single k 1))
    (HermitianSectionH2.denseRange_smoothEmbeddingH2
      (F := Spin4.positiveSpinors) (V := V₊) I s.metric ρ a b ha hb)
    (exists_positiveSecondCoordinate_H2_bound s ρ a b ha hb c d χ hc hd
      (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) (by simp) (by simp)) ψ

/-- The genuine original smooth values uniquely determine the bounded second coordinate. -/
theorem positiveNativeH2ChartSecondDerivative_unique (i k : Fin (Module.finrank ℝ E4))
    (T : Z₊ →L[ℂ] Lp Spin4.positiveSpinors 2 (volume : Measure EuStd))
    (hT : ∀ ψ : Spin4.PositiveSmoothL2 Cₛ s.metric,
      T (HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb ψ) =
        HermitianSectionH2.secondDerivativeL2Linear I c d χ.contMDiff hc hd
          (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)
          (toSection I (riemannianVolumeMeasure I M s.metric) ψ)) :
    T = positiveNativeH2ChartSecondDerivative s ρ a b ha hb c d χ hc hd i k :=
  @DiracH1CutoffJets.extension_unique
    (Spin4.PositiveSmoothL2 Cₛ s.metric) Z₊
    (Lp Spin4.positiveSpinors 2 (volume : Measure EuStd))
    _ _ _ (positiveH2NormedSpace s ρ a b ha hb) _ _ _
    (HermitianSectionH2.smoothEmbeddingH2 (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ρ a b ha hb)
    (HermitianSectionH2.secondDerivativeL2Linear I c d χ.contMDiff hc hd
      (EuclideanSpace.single i 1) (EuclideanSpace.single k 1))
    (HermitianSectionH2.denseRange_smoothEmbeddingH2
      (F := Spin4.positiveSpinors) (V := V₊) I s.metric ρ a b ha hb)
    (exists_positiveSecondCoordinate_H2_bound s ρ a b ha hb c d χ hc hd
      (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) (by simp) (by simp)) T hT

/-- At a defining partition cutoff, the new bounded extension is exactly the original
H2 projection to the ordered coordinate (j,i,k), with no reindexing or carrier replacement. -/
theorem positiveNativeH2ChartSecondDerivative_defining
    (j : J) (i k : Fin (Module.finrank ℝ E4)) :
    positiveNativeH2ChartSecondDerivative s ρ a b ha hb
      (a j) (b j) (ρ j) (ha j) (hb j) i k =
      HermitianSectionH2.secondJetCoordinate (F := Spin4.positiveSpinors) (V := V₊)
        I s.metric ρ a b ha hb j i k :=
  (positiveNativeH2ChartSecondDerivative_unique s ρ a b ha hb
    (a j) (b j) (ρ j) (ha j) (hb j) i k
    (HermitianSectionH2.secondJetCoordinate (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ρ a b ha hb j i k)
    (fun ψ => HermitianSectionH2.secondJetCoordinate_smoothEmbedding
      (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ρ a b ha hb ψ j i k)).symm

/-- The actual ordered second cutoff derivative, extended from the original smooth H2 image.
The first index i is the inner derivative; k is the outer derivative. -/
def negativeNativeH2ChartSecondDerivative (i k : Fin (Module.finrank ℝ E4)) :
    Z₋ →L[ℂ] Lp Spin4.negativeSpinors 2 (volume : Measure EuStd) :=
  DiracH1CutoffJets.extension
    (S := Spin4.NegativeSmoothL2 Cₛ s.metric) (X := Z₋)
    (W := Lp Spin4.negativeSpinors 2 (volume : Measure EuStd))
    (HermitianSectionH2.smoothEmbeddingH2 (F := Spin4.negativeSpinors) (V := V₋)
      I s.metric ρ a b ha hb)
    (HermitianSectionH2.secondDerivativeL2Linear I c d χ.contMDiff hc hd
      (EuclideanSpace.single i 1) (EuclideanSpace.single k 1))

/-- The completed ordered derivative retains its literal original smooth value. -/
theorem negativeNativeH2ChartSecondDerivative_smooth
    (i k : Fin (Module.finrank ℝ E4)) (ψ : Spin4.NegativeSmoothL2 Cₛ s.metric) :
    negativeNativeH2ChartSecondDerivative s ρ a b ha hb c d χ hc hd i k
      (HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb ψ) =
      HermitianSectionH2.secondDerivativeL2Linear I c d χ.contMDiff hc hd
        (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)
        (toSection I (riemannianVolumeMeasure I M s.metric) ψ) :=
  @DiracH1CutoffJets.extension_smooth
    (Spin4.NegativeSmoothL2 Cₛ s.metric) Z₋
    (Lp Spin4.negativeSpinors 2 (volume : Measure EuStd))
    _ _ _ (negativeH2NormedSpace s ρ a b ha hb) _ _ _
    (HermitianSectionH2.smoothEmbeddingH2 (F := Spin4.negativeSpinors) (V := V₋)
      I s.metric ρ a b ha hb)
    (HermitianSectionH2.secondDerivativeL2Linear I c d χ.contMDiff hc hd
      (EuclideanSpace.single i 1) (EuclideanSpace.single k 1))
    (HermitianSectionH2.denseRange_smoothEmbeddingH2
      (F := Spin4.negativeSpinors) (V := V₋) I s.metric ρ a b ha hb)
    (exists_negativeSecondCoordinate_H2_bound s ρ a b ha hb c d χ hc hd
      (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) (by simp) (by simp)) ψ

/-- The genuine original smooth values uniquely determine the bounded second coordinate. -/
theorem negativeNativeH2ChartSecondDerivative_unique (i k : Fin (Module.finrank ℝ E4))
    (T : Z₋ →L[ℂ] Lp Spin4.negativeSpinors 2 (volume : Measure EuStd))
    (hT : ∀ ψ : Spin4.NegativeSmoothL2 Cₛ s.metric,
      T (HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb ψ) =
        HermitianSectionH2.secondDerivativeL2Linear I c d χ.contMDiff hc hd
          (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)
          (toSection I (riemannianVolumeMeasure I M s.metric) ψ)) :
    T = negativeNativeH2ChartSecondDerivative s ρ a b ha hb c d χ hc hd i k :=
  @DiracH1CutoffJets.extension_unique
    (Spin4.NegativeSmoothL2 Cₛ s.metric) Z₋
    (Lp Spin4.negativeSpinors 2 (volume : Measure EuStd))
    _ _ _ (negativeH2NormedSpace s ρ a b ha hb) _ _ _
    (HermitianSectionH2.smoothEmbeddingH2 (F := Spin4.negativeSpinors) (V := V₋)
      I s.metric ρ a b ha hb)
    (HermitianSectionH2.secondDerivativeL2Linear I c d χ.contMDiff hc hd
      (EuclideanSpace.single i 1) (EuclideanSpace.single k 1))
    (HermitianSectionH2.denseRange_smoothEmbeddingH2
      (F := Spin4.negativeSpinors) (V := V₋) I s.metric ρ a b ha hb)
    (exists_negativeSecondCoordinate_H2_bound s ρ a b ha hb c d χ hc hd
      (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) (by simp) (by simp)) T hT

/-- At a defining partition cutoff, the new bounded extension is exactly the original
H2 projection to the ordered coordinate (j,i,k), with no reindexing or carrier replacement. -/
theorem negativeNativeH2ChartSecondDerivative_defining
    (j : J) (i k : Fin (Module.finrank ℝ E4)) :
    negativeNativeH2ChartSecondDerivative s ρ a b ha hb
      (a j) (b j) (ρ j) (ha j) (hb j) i k =
      HermitianSectionH2.secondJetCoordinate (F := Spin4.negativeSpinors) (V := V₋)
        I s.metric ρ a b ha hb j i k :=
  (negativeNativeH2ChartSecondDerivative_unique s ρ a b ha hb
    (a j) (b j) (ρ j) (ha j) (hb j) i k
    (HermitianSectionH2.secondJetCoordinate (F := Spin4.negativeSpinors) (V := V₋)
      I s.metric ρ a b ha hb j i k)
    (fun ψ => HermitianSectionH2.secondJetCoordinate_smoothEmbedding
      (F := Spin4.negativeSpinors) (V := V₋)
      I s.metric ρ a b ha hb ψ j i k)).symm

end Smoothability.SpinSpinCCompatibility
