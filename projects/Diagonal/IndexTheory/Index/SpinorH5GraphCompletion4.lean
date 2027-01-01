import IndexTheory.Index.SpinorH4GraphCompletion4
import IndexTheory.Index.HermitianSectionH5
import Mathlib.Tactic.Linter
/-! Conditional literal H5 completion from one original smooth graph sequence
and an explicit uniform lower estimate. This adapter does not produce that
sequence or assert H5 regularity. The original H1 operator identifies the output. -/
noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.Spin4.H5GraphCompletion4
open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionL2 HermitianSectionH4 HermitianSectionChartL2 WeakDirac4
open HermitianScalarMultiplier SupportedH1Reconstruction4 FiniteJetConvergence
open scoped Manifold ContDiff Topology
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x) (hm : MatchesMetricCoframes (C := C) g q) (R : SpinCFrameRegularity4 A g q)
  {J : Type*} [Fintype J] (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open H1Dirac4 SmoothGraphCompletionEstimate

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
/-- Conditional completion on the literal minimal H5: a uniform smooth lower
estimate and one actual graph sequence suffice. A bounded H5-to-H4 Dirac map
is NOT assumed; the original H1-to-L2 map identifies the output after taking
the higher-domain limit. -/
theorem exists_unique_positiveH5_lift_of_smooth_graph
    (K : ℝ) (hK : 0 ≤ K)
    (hlower : ∀ s : PositiveSmoothL2 C g,
      ‖HermitianSectionH5.smoothEmbeddingH5 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖ ≤ K *
        (‖smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb (positiveTestOperator A g q hm R s)‖ + ‖s‖))
    (s : ℕ → PositiveSmoothL2 C g) (u : PositiveL2Space C g)
    (f : H4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (hu : Tendsto (fun n => positiveSmoothEmbedding C g (s n)) atTop (𝓝 u))
    (hf : Tendsto (fun n => smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
      (positiveTestOperator A g q hm R (s n))) atTop (𝓝 f)) :
    ∃! v : HermitianSectionH5.H5 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
      HermitianSectionH5.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb v = u ∧
      positiveH1Dirac C A g q hm R ρ a b ha hb (HermitianSectionH5.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb v) =
        inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb f ∧ ‖v‖ ≤ K * (‖f‖ + ‖u‖) := by
  let e := HermitianSectionH5.smoothEmbeddingH5 (F := positiveSpinors)
    (V := C.positiveCore.Fiber) I g ρ a b ha hb
  let J := HermitianSectionH5.inclusion (F := positiveSpinors)
    (V := C.positiveCore.Fiber) I g ρ a b ha hb
  let B : PositiveSmoothL2 C g →ₗ[ℂ]
      H4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb :=
    (smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb).comp (positiveTestOperator A g q hm R)
  let T := (positiveH1Dirac C A g q hm R ρ a b ha hb).comp
    (HermitianSectionH5.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
  let Q := HermitianSectionH4.inclusion (F := negativeSpinors)
    (V := C.negativeCore.Fiber) I g ρ a b ha hb
  have hTB (t : PositiveSmoothL2 C g) : T (e t) = Q (B t) := by
    exact (congrArg (positiveH1Dirac C A g q hm R ρ a b ha hb)
      (HermitianSectionH5.toH1_smoothEmbedding (F := positiveSpinors) (V := C.positiveCore.Fiber)
        I g ρ a b ha hb t)).trans
      ((positiveH1Dirac_smooth C A g q hm R ρ a b ha hb t).trans
        (HermitianSectionH4.inclusion_smoothEmbedding (F := negativeSpinors) (V := C.negativeCore.Fiber)
          I g ρ a b ha hb (positiveTestOperator A g q hm R t)).symm)
  have hbnd (t : PositiveSmoothL2 C g) : ‖e t‖ ≤ K * (‖B t‖ + ‖J (e t)‖) := by
    have heq : ‖J (e t)‖ = ‖t‖ :=
      (congrArg norm (HermitianSectionH5.inclusion_smoothEmbedding
        (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb t)).trans
        ((positiveSmoothEmbedding C g).norm_map t)
    exact (hlower t).trans_eq (congrArg (fun z : ℝ => K * (‖B t‖ + z)) heq.symm)
  exact exists_unique_lift_norm_and_output e J
    (HermitianSectionH5.inclusion_injective (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) B T Q hTB K hK hbnd s u f hu hf

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
/-- Conditional completion on the literal minimal H5: a uniform smooth lower
estimate and one actual graph sequence suffice. A bounded H5-to-H4 Dirac map
is NOT assumed; the original H1-to-L2 map identifies the output after taking
the higher-domain limit. -/
theorem exists_unique_negativeH5_lift_of_smooth_graph
    (K : ℝ) (hK : 0 ≤ K)
    (hlower : ∀ s : NegativeSmoothL2 C g,
      ‖HermitianSectionH5.smoothEmbeddingH5 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb s‖ ≤ K *
        (‖smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb (negativeTestOperator A g q hm R s)‖ + ‖s‖))
    (s : ℕ → NegativeSmoothL2 C g) (u : NegativeL2Space C g)
    (f : H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (hu : Tendsto (fun n => negativeSmoothEmbedding C g (s n)) atTop (𝓝 u))
    (hf : Tendsto (fun n => smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
      (negativeTestOperator A g q hm R (s n))) atTop (𝓝 f)) :
    ∃! v : HermitianSectionH5.H5 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb,
      HermitianSectionH5.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb v = u ∧
      negativeH1Dirac C A g q hm R ρ a b ha hb (HermitianSectionH5.toH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb v) =
        inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb f ∧ ‖v‖ ≤ K * (‖f‖ + ‖u‖) := by
  let e := HermitianSectionH5.smoothEmbeddingH5 (F := negativeSpinors)
    (V := C.negativeCore.Fiber) I g ρ a b ha hb
  let J := HermitianSectionH5.inclusion (F := negativeSpinors)
    (V := C.negativeCore.Fiber) I g ρ a b ha hb
  let B : NegativeSmoothL2 C g →ₗ[ℂ]
      H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb :=
    (smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb).comp (negativeTestOperator A g q hm R)
  let T := (negativeH1Dirac C A g q hm R ρ a b ha hb).comp
    (HermitianSectionH5.toH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
  let Q := HermitianSectionH4.inclusion (F := positiveSpinors)
    (V := C.positiveCore.Fiber) I g ρ a b ha hb
  have hTB (t : NegativeSmoothL2 C g) : T (e t) = Q (B t) := by
    exact (congrArg (negativeH1Dirac C A g q hm R ρ a b ha hb)
      (HermitianSectionH5.toH1_smoothEmbedding (F := negativeSpinors) (V := C.negativeCore.Fiber)
        I g ρ a b ha hb t)).trans
      ((negativeH1Dirac_smooth C A g q hm R ρ a b ha hb t).trans
        (HermitianSectionH4.inclusion_smoothEmbedding (F := positiveSpinors) (V := C.positiveCore.Fiber)
          I g ρ a b ha hb (negativeTestOperator A g q hm R t)).symm)
  have hbnd (t : NegativeSmoothL2 C g) : ‖e t‖ ≤ K * (‖B t‖ + ‖J (e t)‖) := by
    have heq : ‖J (e t)‖ = ‖t‖ :=
      (congrArg norm (HermitianSectionH5.inclusion_smoothEmbedding
        (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb t)).trans
        ((negativeSmoothEmbedding C g).norm_map t)
    exact (hlower t).trans_eq (congrArg (fun z : ℝ => K * (‖B t‖ + z)) heq.symm)
  exact exists_unique_lift_norm_and_output e J
    (HermitianSectionH5.inclusion_injective (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) B T Q hTB K hK hbnd s u f hu hf

end IndexTheory.Index.Spin4.H5GraphCompletion4

#lint- only unusedArguments simpNF synTaut
