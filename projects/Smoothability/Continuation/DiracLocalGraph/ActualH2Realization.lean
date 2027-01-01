import Continuation.DiracLocalGraph.GraphClosureRealization
import Continuation.DiracH2SmoothCore.ActualSmoothCore
import Continuation.DiracH2Faithfulness.H2Faithfulness

/-! Source-only staging. The hypothesis is the one simultaneous original smooth
Dirac graph sequence; its geometric production is deliberately a separate gate.
The conclusion uses the unchanged original H2 carrier and actual H2 Dirac map. -/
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



/-- A simultaneous original smooth graph sequence has a unique original H2
realization. This statement does not itself produce the required sequence. -/
theorem existsUnique_positiveNativeH2_of_smooth_graph_sequence
    (u : H1 (F := Spin4.positiveSpinors) (V := V₊) I s.metric ρ a b ha hb)
    (f : H1 (F := Spin4.negativeSpinors) (V := V₋) I s.metric ρ a b ha hb)
    (hseq : ∃ ψ : ℕ → Spin4.PositiveSmoothL2 Cₛ s.metric,
      Tendsto (fun n => smoothEmbeddingH1 I s.metric ρ a b ha hb (ψ n))
        atTop (𝓝 u) ∧
      Tendsto (fun n => smoothEmbeddingH1 I s.metric ρ a b ha hb (D₊ (ψ n)))
        atTop (𝓝 f)) :
    ∃! z : HermitianSectionH2.H2 (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ρ a b ha hb,
      HermitianSectionH2.toH1 I s.metric ρ a b ha hb z = u ∧
        positiveNativeH2Dirac s ρ a b ha hb z = f := by
  exact DiracLocalGraph.existsUnique_of_smooth_graph_sequence
    (positiveNativeH2Graph s ρ a b ha hb)
    (HermitianSectionH2.toH1 (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ρ a b ha hb)
    (positiveNativeH2Dirac s ρ a b ha hb)
    (smoothEmbeddingH1 (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ρ a b ha hb)
    (fun ψ => smoothEmbeddingH1 I s.metric ρ a b ha hb (D₊ ψ))
    (fun _ => rfl)
    (HermitianSectionH2.toH1_injective (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ρ a b ha hb)
    (positiveNativeH2Graph_range_eq_closure_smooth s ρ a b ha hb) u f hseq

/-- A simultaneous original smooth graph sequence has a unique original H2
realization. This statement does not itself produce the required sequence. -/
theorem existsUnique_negativeNativeH2_of_smooth_graph_sequence
    (u : H1 (F := Spin4.negativeSpinors) (V := V₋) I s.metric ρ a b ha hb)
    (f : H1 (F := Spin4.positiveSpinors) (V := V₊) I s.metric ρ a b ha hb)
    (hseq : ∃ ψ : ℕ → Spin4.NegativeSmoothL2 Cₛ s.metric,
      Tendsto (fun n => smoothEmbeddingH1 I s.metric ρ a b ha hb (ψ n))
        atTop (𝓝 u) ∧
      Tendsto (fun n => smoothEmbeddingH1 I s.metric ρ a b ha hb (D₋ (ψ n)))
        atTop (𝓝 f)) :
    ∃! z : HermitianSectionH2.H2 (F := Spin4.negativeSpinors) (V := V₋)
      I s.metric ρ a b ha hb,
      HermitianSectionH2.toH1 I s.metric ρ a b ha hb z = u ∧
        negativeNativeH2Dirac s ρ a b ha hb z = f := by
  exact DiracLocalGraph.existsUnique_of_smooth_graph_sequence
    (negativeNativeH2Graph s ρ a b ha hb)
    (HermitianSectionH2.toH1 (F := Spin4.negativeSpinors) (V := V₋)
      I s.metric ρ a b ha hb)
    (negativeNativeH2Dirac s ρ a b ha hb)
    (smoothEmbeddingH1 (F := Spin4.negativeSpinors) (V := V₋)
      I s.metric ρ a b ha hb)
    (fun ψ => smoothEmbeddingH1 I s.metric ρ a b ha hb (D₋ ψ))
    (fun _ => rfl)
    (HermitianSectionH2.toH1_injective (F := Spin4.negativeSpinors) (V := V₋)
      I s.metric ρ a b ha hb)
    (negativeNativeH2Graph_range_eq_closure_smooth s ρ a b ha hb) u f hseq

end Smoothability.SpinSpinCCompatibility
