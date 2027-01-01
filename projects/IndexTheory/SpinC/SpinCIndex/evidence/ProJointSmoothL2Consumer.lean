import IndexTheory.Index.SpinorL2Space4

/-! An actual jointly smooth original output section has its SAME original
smooth-L2 representative, pointwise evaluation and integral norm law on the
compact manifold. No differentiability in the L2 norm or H4 lift is inferred. -/

noncomputable section
open Bundle DifferentialGeometry MeasureTheory
open DifferentialGeometry.Integral.Measure
open IndexTheory.Index.Spin4
open IndexTheory.Index.HermitianSectionL2
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.ProJointSmoothL2Consumer

private abbrev Model4 := EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ Model4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  [TopologicalSpace P] [ChartedSpace HP P]
  {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Construct the actual positive smooth-L2 sections with their original
pointwise values and completed-Hilbert integral norm. -/
theorem originalPositiveJointSection_smoothL2
    (σ : P → ∀ y, C.positiveCore.Fiber y)
    (hσ : ContMDiff (IP.prod I) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun z : P × M => (⟨z.2, σ z.1 z.2⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber))) :
    ∃ s : P → PositiveSmoothL2 C g,
      (∀ p y, toSection I (riemannianVolumeMeasure I M g) (s p) y = σ p y) ∧
      ∀ p, ‖positiveSmoothEmbedding C g (s p)‖ ^ 2 =
        ∫ y, ‖σ p y‖ ^ 2 ∂riemannianVolumeMeasure I M g := by
  let s : P → PositiveSmoothL2 C g := fun p =>
    ⟨σ p, hσ.comp (contMDiff_const.prodMk contMDiff_id)⟩
  refine ⟨s, fun _ _ => rfl, ?_⟩
  intro p
  exact norm_smoothEmbedding_sq I (riemannianVolumeMeasure I M g) (s p)

/-- Construct the actual negative smooth-L2 sections with the SAME original
volume and their completed-Hilbert integral norm. -/
theorem originalNegativeJointSection_smoothL2
    (σ : P → ∀ y, C.negativeCore.Fiber y)
    (hσ : ContMDiff (IP.prod I) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun z : P × M => (⟨z.2, σ z.1 z.2⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber))) :
    ∃ s : P → NegativeSmoothL2 C g,
      (∀ p y, toSection I (riemannianVolumeMeasure I M g) (s p) y = σ p y) ∧
      ∀ p, ‖negativeSmoothEmbedding C g (s p)‖ ^ 2 =
        ∫ y, ‖σ p y‖ ^ 2 ∂riemannianVolumeMeasure I M g := by
  let s : P → NegativeSmoothL2 C g := fun p =>
    ⟨σ p, hσ.comp (contMDiff_const.prodMk contMDiff_id)⟩
  refine ⟨s, fun _ _ => rfl, ?_⟩
  intro p
  exact norm_smoothEmbedding_sq I (riemannianVolumeMeasure I M g) (s p)

#check @originalPositiveJointSection_smoothL2
#print axioms originalPositiveJointSection_smoothL2
#check @originalNegativeJointSection_smoothL2
#print axioms originalNegativeJointSection_smoothL2

end IndexTheory.SpinCIndex.ProJointSmoothL2Consumer
