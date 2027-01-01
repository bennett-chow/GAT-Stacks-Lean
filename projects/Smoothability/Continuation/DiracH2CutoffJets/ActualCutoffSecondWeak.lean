import Continuation.DiracH2CutoffJets.ActualCutoffSecondJets

/-! Genuine scalarized weak partials of the actual first cutoff derivative on original H2.

The predecessor is the already constructed H1 derivative composed with original H2.toH1.
A single dense original smooth H2 sequence proves the weak law; no weak derivative premise
is added. For indices (i,k), the weak derivative is k of the first derivative indexed by i.
The two smooth restriction laws are used without expansive rewriting.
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

/-- The completed ordered second derivative is the k-th scalarized weak derivative
of the actual first derivative i, after the original H2-to-H1 projection. -/
theorem positiveNativeH2ChartSecondDerivative_hasWeakPartialDeriv
    (i k : Fin (Module.finrank ℝ E4)) (z : Z₊) :
    ∀ L : Spin4.positiveSpinors →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv k
      (fun y => L
        (positiveNativeH2ChartSecondDerivative s ρ a b ha hb c d χ hc hd i k z y))
      (fun y => L (positiveNativeH1ChartDerivative s ρ a b ha hb c d χ hc hd i
        (HermitianSectionH2.toH1 I s.metric ρ a b ha hb z) y)) Set.univ := by
  exact @DiracH1CutoffJets.weak_partial_of_dense_extensions
    (Spin4.PositiveSmoothL2 Cₛ s.metric) Z₊
    _ _ _ (positiveH2NormedSpace s ρ a b ha hb)
    (Module.finrank ℝ E4) Spin4.positiveSpinors _ _ _
    k (HermitianSectionH2.smoothEmbeddingH2 (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ρ a b ha hb)
    (HermitianSectionH2.denseRange_smoothEmbeddingH2 I s.metric ρ a b ha hb)
    (fun ψ y => fderiv ℝ
      (chartCoordinatesLinear I c d χ
        (toSection I (riemannianVolumeMeasure I M s.metric) ψ)) y
      (EuclideanSpace.single i 1))
    (fun ψ => (HermitianSectionH2.derivativeCoordinates_contDiff
      I c d χ.contMDiff hc hd
      (toSection I (riemannianVolumeMeasure I M s.metric) ψ)
      (EuclideanSpace.single i 1)).of_le (by simp))
    (fun ψ => chartCoordinates_fderiv_memLp I c d χ.contMDiff hc hd
      (toSection I (riemannianVolumeMeasure I M s.metric) ψ) (EuclideanSpace.single i 1))
    (fun ψ => HermitianSectionH2.secondDerivativeCoordinates_memLp I c d χ.contMDiff hc hd
      (toSection I (riemannianVolumeMeasure I M s.metric) ψ)
      (EuclideanSpace.single i 1) (EuclideanSpace.single k 1))
    ((positiveNativeH1ChartDerivative s ρ a b ha hb c d χ hc hd i).comp
      (HermitianSectionH2.toH1 (F := Spin4.positiveSpinors) (V := V₊)
        I s.metric ρ a b ha hb))
    (positiveNativeH2ChartSecondDerivative s ρ a b ha hb c d χ hc hd i k)
    (fun ψ => positiveNativeH1ChartDerivative_smooth s ρ a b ha hb c d χ hc hd i ψ)
    (fun ψ => positiveNativeH2ChartSecondDerivative_smooth
      s ρ a b ha hb c d χ hc hd i k ψ) z

/-- The completed ordered second derivative is the k-th scalarized weak derivative
of the actual first derivative i, after the original H2-to-H1 projection. -/
theorem negativeNativeH2ChartSecondDerivative_hasWeakPartialDeriv
    (i k : Fin (Module.finrank ℝ E4)) (z : Z₋) :
    ∀ L : Spin4.negativeSpinors →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv k
      (fun y => L
        (negativeNativeH2ChartSecondDerivative s ρ a b ha hb c d χ hc hd i k z y))
      (fun y => L (negativeNativeH1ChartDerivative s ρ a b ha hb c d χ hc hd i
        (HermitianSectionH2.toH1 I s.metric ρ a b ha hb z) y)) Set.univ := by
  exact @DiracH1CutoffJets.weak_partial_of_dense_extensions
    (Spin4.NegativeSmoothL2 Cₛ s.metric) Z₋
    _ _ _ (negativeH2NormedSpace s ρ a b ha hb)
    (Module.finrank ℝ E4) Spin4.negativeSpinors _ _ _
    k (HermitianSectionH2.smoothEmbeddingH2 (F := Spin4.negativeSpinors) (V := V₋)
      I s.metric ρ a b ha hb)
    (HermitianSectionH2.denseRange_smoothEmbeddingH2 I s.metric ρ a b ha hb)
    (fun ψ y => fderiv ℝ
      (chartCoordinatesLinear I c d χ
        (toSection I (riemannianVolumeMeasure I M s.metric) ψ)) y
      (EuclideanSpace.single i 1))
    (fun ψ => (HermitianSectionH2.derivativeCoordinates_contDiff
      I c d χ.contMDiff hc hd
      (toSection I (riemannianVolumeMeasure I M s.metric) ψ)
      (EuclideanSpace.single i 1)).of_le (by simp))
    (fun ψ => chartCoordinates_fderiv_memLp I c d χ.contMDiff hc hd
      (toSection I (riemannianVolumeMeasure I M s.metric) ψ) (EuclideanSpace.single i 1))
    (fun ψ => HermitianSectionH2.secondDerivativeCoordinates_memLp I c d χ.contMDiff hc hd
      (toSection I (riemannianVolumeMeasure I M s.metric) ψ)
      (EuclideanSpace.single i 1) (EuclideanSpace.single k 1))
    ((negativeNativeH1ChartDerivative s ρ a b ha hb c d χ hc hd i).comp
      (HermitianSectionH2.toH1 (F := Spin4.negativeSpinors) (V := V₋)
        I s.metric ρ a b ha hb))
    (negativeNativeH2ChartSecondDerivative s ρ a b ha hb c d χ hc hd i k)
    (fun ψ => negativeNativeH1ChartDerivative_smooth s ρ a b ha hb c d χ hc hd i ψ)
    (fun ψ => negativeNativeH2ChartSecondDerivative_smooth
      s ρ a b ha hb c d χ hc hd i k ψ) z

end Smoothability.SpinSpinCCompatibility
