import Continuation.DiracLocalGraph.All
import Continuation.DiracLocalGraph.GenericConsumer
import Continuation.DiracLocalGraph.WeakConsumer

/-! Receiving consumers: original smooth data and arbitrary original H1 graph pairs. -/
noncomputable section
open Bundle Set Filter MeasureTheory IndexTheory.Index
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff Topology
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
variable {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] (s : TangentSpinLift I M)
private local instance realizationBorel : MeasurableSpace M := borel M
private local instance realizationBorelSpace : BorelSpace M := ⟨rfl⟩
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
local notation "Aₛ" => spinCConnectionForms s.smoothFrameLiftCover
local notation "qₛ" => metricCoframe s.smoothFrameLiftCover
local notation "hmₛ" => spinCCocycle_matchesCoframes s.smoothFrameLiftCover
local notation "Rₛ" => spinCFrameRegularity s.smoothFrameLiftCover
local notation "D₊" => Spin4.WeakDirac4.positiveTestOperator Aₛ s.metric qₛ hmₛ Rₛ
local notation "D₋" => Spin4.WeakDirac4.negativeTestOperator Aₛ s.metric qₛ hmₛ Rₛ



example (ψ : Spin4.PositiveSmoothL2 Cₛ s.metric) :
    ∃! z : HermitianSectionH2.H2 (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ρ a b ha hb,
      HermitianSectionH2.toH1 I s.metric ρ a b ha hb z =
        smoothEmbeddingH1 I s.metric ρ a b ha hb ψ ∧
      positiveNativeH2Dirac s ρ a b ha hb z =
        smoothEmbeddingH1 I s.metric ρ a b ha hb (D₊ ψ) :=
  existsUnique_positiveNativeH2_of_H1_Dirac s ρ a b ha hb
    (smoothEmbeddingH1 I s.metric ρ a b ha hb ψ)
    (smoothEmbeddingH1 I s.metric ρ a b ha hb (D₊ ψ))
    (positiveNativeH1Dirac_testOperator s ρ a b ha hb ψ)

example
    (u : H1 (F := Spin4.positiveSpinors) (V := V₊) I s.metric ρ a b ha hb)
    (f : H1 (F := Spin4.negativeSpinors) (V := V₋) I s.metric ρ a b ha hb)
    (hD : positiveNativeH1Dirac s ρ a b ha hb u = inclusion I s.metric ρ a b ha hb f) :
    ∃ ψ : ℕ → Spin4.PositiveSmoothL2 Cₛ s.metric,
      Tendsto (fun n => smoothEmbeddingH1 I s.metric ρ a b ha hb (ψ n)) atTop (𝓝 u) ∧
      Tendsto (fun n => smoothEmbeddingH1 I s.metric ρ a b ha hb (D₊ (ψ n)))
        atTop (𝓝 f) :=
  exists_positiveNativeH1Graph_approximation s ρ a b ha hb u f hD

example (ψ : Spin4.NegativeSmoothL2 Cₛ s.metric) :
    ∃! z : HermitianSectionH2.H2 (F := Spin4.negativeSpinors) (V := V₋)
      I s.metric ρ a b ha hb,
      HermitianSectionH2.toH1 I s.metric ρ a b ha hb z =
        smoothEmbeddingH1 I s.metric ρ a b ha hb ψ ∧
      negativeNativeH2Dirac s ρ a b ha hb z =
        smoothEmbeddingH1 I s.metric ρ a b ha hb (D₋ ψ) :=
  existsUnique_negativeNativeH2_of_H1_Dirac s ρ a b ha hb
    (smoothEmbeddingH1 I s.metric ρ a b ha hb ψ)
    (smoothEmbeddingH1 I s.metric ρ a b ha hb (D₋ ψ))
    (negativeNativeH1Dirac_testOperator s ρ a b ha hb ψ)

example
    (u : H1 (F := Spin4.negativeSpinors) (V := V₋) I s.metric ρ a b ha hb)
    (f : H1 (F := Spin4.positiveSpinors) (V := V₊) I s.metric ρ a b ha hb)
    (hD : negativeNativeH1Dirac s ρ a b ha hb u = inclusion I s.metric ρ a b ha hb f) :
    ∃ ψ : ℕ → Spin4.NegativeSmoothL2 Cₛ s.metric,
      Tendsto (fun n => smoothEmbeddingH1 I s.metric ρ a b ha hb (ψ n)) atTop (𝓝 u) ∧
      Tendsto (fun n => smoothEmbeddingH1 I s.metric ρ a b ha hb (D₋ (ψ n)))
        atTop (𝓝 f) :=
  exists_negativeNativeH1Graph_approximation s ρ a b ha hb u f hD

end Smoothability.SpinSpinCCompatibility
