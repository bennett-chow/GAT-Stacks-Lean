import Continuation.DiracH2LocalGraph.All

/-! Independent smooth-pair consumers of the native simultaneous H2 graph endpoints. -/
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
private local instance supportedBoundBorel : MeasurableSpace M := borel M
private local instance supportedBoundBorelSpace : BorelSpace M := ⟨rfl⟩
open HermitianSectionL2 HermitianSectionH1 HermitianSectionChartL2
variable {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ s.smoothFrameLiftCover.cover (b j))
attribute [local instance] positiveEnergyH1Inner positiveEnergyL2Inner
  positiveEnergyTargetInner positiveEnergyH1Complete
  negativeEnergyH1Inner negativeEnergyL2Inner negativeEnergyTargetInner negativeEnergyH1Complete

local notation "Cₛ" => spinCCocycle s.smoothFrameLiftCover
local notation "Aₛ" => spinCConnectionForms s.smoothFrameLiftCover
local notation "qₛ" => metricCoframe s.smoothFrameLiftCover
local notation "hmₛ" => spinCCocycle_matchesCoframes s.smoothFrameLiftCover
local notation "Rₛ" => spinCFrameRegularity s.smoothFrameLiftCover
local notation "V₊" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.positiveCore Cₛ)
local notation "V₋" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.negativeCore Cₛ)
local notation "H₊" => HermitianSectionH2.H2 (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ρ a b ha hb
local notation "H₋" => HermitianSectionH2.H2 (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ρ a b ha hb
local notation "D₊" => Spin4.WeakDirac4.positiveTestOperator Aₛ s.metric qₛ hmₛ Rₛ
local notation "D₋" => Spin4.WeakDirac4.negativeTestOperator Aₛ s.metric qₛ hmₛ Rₛ

/-- The native graph equation for an actual smooth pair discharges the approximation premise. -/
example (ψ : Spin4.PositiveSmoothL2 Cₛ s.metric) :
    ∃ φ : ℕ → Spin4.PositiveSmoothL2 Cₛ s.metric,
      Tendsto (fun n => HermitianSectionH2.smoothEmbeddingH2
        I s.metric ρ a b ha hb (φ n)) atTop
        (𝓝 (HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb ψ)) ∧
      Tendsto (fun n => HermitianSectionH2.smoothEmbeddingH2
        I s.metric ρ a b ha hb (D₊ (φ n))) atTop
        (𝓝 (HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb (D₊ ψ))) :=
  exists_positiveNativeH2Graph_approximation s ρ a b ha hb
    (HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb ψ)
    (HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb (D₊ ψ))
    (positiveNativeH2Dirac_smooth s ρ a b ha hb ψ)

/-- The native graph equation for an actual smooth pair discharges the approximation premise. -/
example (ψ : Spin4.NegativeSmoothL2 Cₛ s.metric) :
    ∃ φ : ℕ → Spin4.NegativeSmoothL2 Cₛ s.metric,
      Tendsto (fun n => HermitianSectionH2.smoothEmbeddingH2
        I s.metric ρ a b ha hb (φ n)) atTop
        (𝓝 (HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb ψ)) ∧
      Tendsto (fun n => HermitianSectionH2.smoothEmbeddingH2
        I s.metric ρ a b ha hb (D₋ (φ n))) atTop
        (𝓝 (HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb (D₋ ψ))) :=
  exists_negativeNativeH2Graph_approximation s ρ a b ha hb
    (HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb ψ)
    (HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb (D₋ ψ))
    (negativeNativeH2Dirac_smooth s ρ a b ha hb ψ)

end Smoothability.SpinSpinCCompatibility
