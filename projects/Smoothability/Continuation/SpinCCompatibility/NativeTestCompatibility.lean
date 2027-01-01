import Continuation.SpinCCompatibility.NativeH1Compatibility
import Continuation.SpinCCompatibility.FrameRegularity
import Continuation.SpinCCompatibility.Donor.NativeSmoothTestOperators

/-! # Equality with the original generic smooth SpinC Dirac test operators -/
noncomputable section
open Bundle Set IndexTheory.Index
open scoped Manifold ContDiff
namespace Smoothability.SpinSpinCCompatibility
private local instance nativeTestCompatibility_positive_norm :
    NormedAddCommGroup Spin4.positiveSpinors :=
  inferInstance
private local instance nativeTestCompatibility_positive_inner :
    InnerProductSpace ℂ Spin4.positiveSpinors :=
  inferInstance
private local instance nativeTestCompatibility_positive_real
    : NormedSpace ℝ Spin4.positiveSpinors :=
  inferInstance
private local instance nativeTestCompatibility_negative_norm :
    NormedAddCommGroup Spin4.negativeSpinors :=
  inferInstance
private local instance nativeTestCompatibility_negative_inner :
    InnerProductSpace ℂ Spin4.negativeSpinors :=
  inferInstance
private local instance nativeTestCompatibility_negative_real
    : NormedSpace ℝ Spin4.negativeSpinors :=
  inferInstance
variable {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] (s : TangentSpinLift I M)
private local instance nativeTestBorel : MeasurableSpace M := borel M
private local instance nativeTestBorelSpace : BorelSpace M := ⟨rfl⟩

/-- Equality of complex-linear maps with the original generic donor test operator. -/
theorem positiveNativeSmoothDirac_eq_testOperator :
    positiveNativeSmoothDirac s = Spin4.WeakDirac4.positiveTestOperator
      (spinCConnectionForms s.smoothFrameLiftCover) s.metric
      (metricCoframe s.smoothFrameLiftCover)
      (spinCCocycle_matchesCoframes s.smoothFrameLiftCover)
      (spinCFrameRegularity s.smoothFrameLiftCover) := by
  apply LinearMap.ext
  intro ψ
  apply ContMDiffSection.ext
  intro x
  rfl

/-- Equality of complex-linear maps with the original generic donor test operator. -/
theorem negativeNativeSmoothDirac_eq_testOperator :
    negativeNativeSmoothDirac s = Spin4.WeakDirac4.negativeTestOperator
      (spinCConnectionForms s.smoothFrameLiftCover) s.metric
      (metricCoframe s.smoothFrameLiftCover)
      (spinCCocycle_matchesCoframes s.smoothFrameLiftCover)
      (spinCFrameRegularity s.smoothFrameLiftCover) := by
  apply LinearMap.ext
  intro ψ
  apply ContMDiffSection.ext
  intro x
  rfl

open HermitianSectionH1
variable {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ s.smoothFrameLiftCover.cover (b j))

/-- The native H1 extension restricts to the original generic donor smooth test map. -/
theorem positiveNativeH1Dirac_testOperator
    (ψ : Spin4.PositiveSmoothL2 (spinCCocycle s.smoothFrameLiftCover) s.metric) :
    positiveNativeH1Dirac s ρ a b ha hb (smoothEmbeddingH1 I s.metric ρ a b ha hb ψ) =
      Spin4.negativeSmoothEmbedding (spinCCocycle s.smoothFrameLiftCover) s.metric
        (Spin4.WeakDirac4.positiveTestOperator
            (spinCConnectionForms s.smoothFrameLiftCover) s.metric
            (metricCoframe s.smoothFrameLiftCover)
            (spinCCocycle_matchesCoframes s.smoothFrameLiftCover)
            (spinCFrameRegularity s.smoothFrameLiftCover) ψ) := by
  simpa only [positiveNativeSmoothDirac_eq_testOperator s] using
    positiveNativeH1Dirac_smooth s ρ a b ha hb ψ

/-- The original generic test operator has a proved graph bound for this Spin geometry. -/
theorem exists_positiveTestOperator_spin_bound :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ ψ : Spin4.PositiveSmoothL2 (spinCCocycle s.smoothFrameLiftCover) s.metric,
        ‖Spin4.negativeSmoothEmbedding (spinCCocycle s.smoothFrameLiftCover) s.metric
          (Spin4.WeakDirac4.positiveTestOperator
            (spinCConnectionForms s.smoothFrameLiftCover) s.metric
            (metricCoframe s.smoothFrameLiftCover)
            (spinCCocycle_matchesCoframes s.smoothFrameLiftCover)
            (spinCFrameRegularity s.smoothFrameLiftCover) ψ)‖ ≤
            B * ‖smoothEmbeddingH1 I s.metric ρ a b ha hb ψ‖ := by
  simpa only [positiveNativeSmoothDirac_eq_testOperator s] using
    exists_positiveNativeSmoothDirac_bound s ρ a b ha hb

/-- The native H1 extension restricts to the original generic donor smooth test map. -/
theorem negativeNativeH1Dirac_testOperator
    (ψ : Spin4.NegativeSmoothL2 (spinCCocycle s.smoothFrameLiftCover) s.metric) :
    negativeNativeH1Dirac s ρ a b ha hb (smoothEmbeddingH1 I s.metric ρ a b ha hb ψ) =
      Spin4.positiveSmoothEmbedding (spinCCocycle s.smoothFrameLiftCover) s.metric
        (Spin4.WeakDirac4.negativeTestOperator
            (spinCConnectionForms s.smoothFrameLiftCover) s.metric
            (metricCoframe s.smoothFrameLiftCover)
            (spinCCocycle_matchesCoframes s.smoothFrameLiftCover)
            (spinCFrameRegularity s.smoothFrameLiftCover) ψ) := by
  simpa only [negativeNativeSmoothDirac_eq_testOperator s] using
    negativeNativeH1Dirac_smooth s ρ a b ha hb ψ

/-- The original generic test operator has a proved graph bound for this Spin geometry. -/
theorem exists_negativeTestOperator_spin_bound :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ ψ : Spin4.NegativeSmoothL2 (spinCCocycle s.smoothFrameLiftCover) s.metric,
        ‖Spin4.positiveSmoothEmbedding (spinCCocycle s.smoothFrameLiftCover) s.metric
          (Spin4.WeakDirac4.negativeTestOperator
            (spinCConnectionForms s.smoothFrameLiftCover) s.metric
            (metricCoframe s.smoothFrameLiftCover)
            (spinCCocycle_matchesCoframes s.smoothFrameLiftCover)
            (spinCFrameRegularity s.smoothFrameLiftCover) ψ)‖ ≤
            B * ‖smoothEmbeddingH1 I s.metric ρ a b ha hb ψ‖ := by
  simpa only [negativeNativeSmoothDirac_eq_testOperator s] using
    exists_negativeNativeSmoothDirac_bound s ρ a b ha hb

end Smoothability.SpinSpinCCompatibility
