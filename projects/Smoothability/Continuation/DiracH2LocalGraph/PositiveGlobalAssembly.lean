import Continuation.DiracH2LocalGraph.ActualPositiveApproximation
import Continuation.DiracH2LocalGraph.AdditiveFiniteGraph
import Continuation.DiracLocalGraph.ScalarPartition
import Continuation.DiracSupportedGraph.ActualLocalizedL2
import Continuation.SpinCCompatibility.NativeTestCompatibility
import Continuation.SpinCCompatibility.H1InclusionCompatibility

/-! Finite assembly of produced original local graph sequences. -/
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

private local instance globalPositiveH2NormedGroup : NormedAddCommGroup H₊ := inferInstance
private local instance globalPositiveH2NormedSpace : NormedSpace ℂ H₊ := by
  unfold HermitianSectionH2.H2 HermitianSectionH2.h2Submodule
  infer_instance
private local instance globalNegativeH2NormedGroup : NormedAddCommGroup H₋ := inferInstance
private local instance globalNegativeH2NormedSpace : NormedSpace ℂ H₋ := by
  unfold HermitianSectionH2.H2 HermitianSectionH2.h2Submodule
  infer_instance

private def globalPositivee : Spin4.PositiveSmoothL2 Cₛ s.metric →ₗ[ℂ] H₊ :=
  HermitianSectionH2.smoothEmbeddingH2 (F := Spin4.positiveSpinors) (V := V₊)
    I s.metric ρ a b ha hb
private def globalPositived : Spin4.PositiveSmoothL2 Cₛ s.metric →ₗ[ℂ] H₋ :=
  (HermitianSectionH2.smoothEmbeddingH2 (F := Spin4.negativeSpinors) (V := V₋)
    I s.metric ρ a b ha hb).comp D₊
private def globalPositiveiA : H₊ →L[ℂ] Spin4.PositiveL2Space Cₛ s.metric :=
  HermitianSectionH2.inclusion (F := Spin4.positiveSpinors) (V := V₊)
    I s.metric ρ a b ha hb
private def globalPositiveiB : H₋ →L[ℂ] Spin4.NegativeL2Space Cₛ s.metric :=
  HermitianSectionH2.inclusion (F := Spin4.negativeSpinors) (V := V₋)
    I s.metric ρ a b ha hb
private def globalPositiveD : H₊ →L[ℂ] Spin4.NegativeL2Space Cₛ s.metric :=
  (positiveNativeH1Dirac s ρ a b ha hb).comp
    (HermitianSectionH2.toH1 (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ρ a b ha hb)

local notation "e" => globalPositivee s ρ a b ha hb
local notation "d" => globalPositived s ρ a b ha hb
local notation "iA" => globalPositiveiA s ρ a b ha hb
local notation "iB" => globalPositiveiB s ρ a b ha hb
local notation "D" => globalPositiveD s ρ a b ha hb

private theorem globalPositiveSquare : ∀ φ, D (e φ) = iB (d φ) := by
  intro φ
  exact positiveNativeH1Dirac_testOperator s ρ a b ha hb φ

private theorem globalPositivePartition (u : H₊) :
    ∑ j, positiveNativeL2Multiplier s (ρ j) (iA u) = iA u := by
  exact HermitianScalarMultiplier.sum_multiplierL2
    (F := Spin4.positiveSpinors) (V := V₊) I
    (riemannianVolumeMeasure I M s.metric)
    (fun j x => ρ j x) (fun j => (ρ j).contMDiff)
    (fun x => by simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (Set.mem_univ x))
    (iA u)

private theorem globalPositiveLocal (u : H₊) (f : H₋)
    (huf : D u = iB f) (j : J) :
    DiracLocalGraph.HasLocalizedGraphApproximation e d iA
      (positiveNativeL2Multiplier s (ρ j) (iA u)) := by
  exact exists_positiveNativeH2_local_graph_approximation
    s ρ a b ha hb (a j) (b j) (ρ j) (ha j) (hb j) u f huf

/-- Every actual original H2 Dirac pair is the simultaneous H2 limit
of one sequence of original smooth sections and their actual Dirac images. -/
theorem exists_positiveNativeH2Graph_approximation_of_nativeH1
    (u : H₊) (f : H₋)
    (huf : positiveNativeH1Dirac s ρ a b ha hb
        (HermitianSectionH2.toH1 I s.metric ρ a b ha hb u) =
      HermitianSectionH2.inclusion I s.metric ρ a b ha hb f) :
    ∃ ψ : ℕ → Spin4.PositiveSmoothL2 Cₛ s.metric,
      Tendsto (fun n => HermitianSectionH2.smoothEmbeddingH2
        I s.metric ρ a b ha hb (ψ n)) atTop (𝓝 u) ∧
      Tendsto (fun n => HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb (D₊ (ψ n)))
        atTop (𝓝 f) := by
  classical
  apply DiracLocalGraph.exists_finite_additive_graph_approximation
    (S := Spin4.PositiveSmoothL2 Cₛ s.metric) (A := H₊) (B := H₋)
    (LA := Spin4.PositiveL2Space Cₛ s.metric)
    (LB := Spin4.NegativeL2Space Cₛ s.metric) 
    (e).toAddMonoidHom (d).toAddMonoidHom
    (iA).toAddMonoidHom (positiveDonorH2Inclusion_injective s ρ a b ha hb)
    (iB).toAddMonoidHom (negativeDonorH2Inclusion_injective s ρ a b ha hb) (iB).continuous
    (D).toAddMonoidHom (D).continuous (globalPositiveSquare s ρ a b ha hb)
    (fun j => ⇑(positiveNativeL2Multiplier s (ρ j))) u f
    (globalPositivePartition s ρ a b ha hb u) huf
  exact globalPositiveLocal s ρ a b ha hb u f huf

/-- Every native H2 Dirac pair admits one simultaneous smooth approximation in the
original H2 spaces, retaining the actual Dirac image on the same smooth sequence. -/
theorem exists_positiveNativeH2Graph_approximation
    (u : H₊) (f : H₋)
    (huf : positiveNativeH2Dirac s ρ a b ha hb u =
      HermitianSectionH2.toH1 I s.metric ρ a b ha hb f) :
    ∃ ψ : ℕ → Spin4.PositiveSmoothL2 Cₛ s.metric,
      Tendsto (fun n => HermitianSectionH2.smoothEmbeddingH2
        I s.metric ρ a b ha hb (ψ n)) atTop (𝓝 u) ∧
      Tendsto (fun n => HermitianSectionH2.smoothEmbeddingH2
        I s.metric ρ a b ha hb (D₊ (ψ n))) atTop (𝓝 f) := by
  apply exists_positiveNativeH2Graph_approximation_of_nativeH1 s ρ a b ha hb u f
  have hsquare := DFunLike.congr_fun (positiveNativeH2Dirac_nativeH1_square s ρ a b ha hb) u
  exact hsquare.symm.trans (congrArg (HermitianSectionH1.inclusion I s.metric ρ a b ha hb) huf)

end Smoothability.SpinSpinCCompatibility
