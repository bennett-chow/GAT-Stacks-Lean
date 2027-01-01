import IndexTheory.Index.SpinorL2Space4

/-! Original smooth-L2 norm bounds from actual pointwise Hermitian norms. -/

noncomputable section
open Bundle DifferentialGeometry MeasureTheory
open DifferentialGeometry.Integral.Measure
open IndexTheory.Index.Spin4
open IndexTheory.Index.HermitianSectionL2
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.ProSmoothL2NormConsumer

private abbrev Model4 := EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ Model4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


/-- A pointwise bound gives the actual original L2 norm bound, with exactly
the original volume factor. No new norm or Sobolev realization is introduced. -/
theorem originalPositiveSmoothL2_norm_le_constant
    (s : PositiveSmoothL2 C g) {b : ℝ} (hb : 0 ≤ b)
    (hs : ∀ y, ‖toSection I (riemannianVolumeMeasure I M g) s y‖ ≤ b) :
    ‖positiveSmoothEmbedding C g s‖ ≤ b * Real.sqrt ((riemannianVolumeMeasure I M g) Set.univ).toReal := by
  have hi : Integrable (fun y => ‖toSection I (riemannianVolumeMeasure I M g) s y‖ ^ 2)
      (riemannianVolumeMeasure I M g) := by
    simpa only [inner_self_eq_norm_sq] using (integrable_inner I (riemannianVolumeMeasure I M g) s s).re
  have hn : ‖positiveSmoothEmbedding C g s‖ ^ 2 =
      ∫ y, ‖toSection I (riemannianVolumeMeasure I M g) s y‖ ^ 2 ∂riemannianVolumeMeasure I M g :=
    norm_smoothEmbedding_sq I (riemannianVolumeMeasure I M g) s
  have hsq : ‖positiveSmoothEmbedding C g s‖ ^ 2 ≤
      ((riemannianVolumeMeasure I M g) Set.univ).toReal * b ^ 2 := by
    rw [hn]
    calc
      _ ≤ ∫ _ : M, b ^ 2 ∂riemannianVolumeMeasure I M g :=
        integral_mono hi (integrable_const _) (fun y => (sq_le_sq₀ (norm_nonneg _) hb).mpr (hs y))
      _ = _ := by simp only [integral_const, smul_eq_mul, measureReal_def]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hb (Real.sqrt_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
  exact hsq.trans_eq (mul_comm _ _)

#check @originalPositiveSmoothL2_norm_le_constant
#print axioms originalPositiveSmoothL2_norm_le_constant

/-- A pointwise bound gives the actual original L2 norm bound, with exactly
the original volume factor. No new norm or Sobolev realization is introduced. -/
theorem originalNegativeSmoothL2_norm_le_constant
    (s : NegativeSmoothL2 C g) {b : ℝ} (hb : 0 ≤ b)
    (hs : ∀ y, ‖toSection I (riemannianVolumeMeasure I M g) s y‖ ≤ b) :
    ‖negativeSmoothEmbedding C g s‖ ≤ b * Real.sqrt ((riemannianVolumeMeasure I M g) Set.univ).toReal := by
  have hi : Integrable (fun y => ‖toSection I (riemannianVolumeMeasure I M g) s y‖ ^ 2)
      (riemannianVolumeMeasure I M g) := by
    simpa only [inner_self_eq_norm_sq] using (integrable_inner I (riemannianVolumeMeasure I M g) s s).re
  have hn : ‖negativeSmoothEmbedding C g s‖ ^ 2 =
      ∫ y, ‖toSection I (riemannianVolumeMeasure I M g) s y‖ ^ 2 ∂riemannianVolumeMeasure I M g :=
    norm_smoothEmbedding_sq I (riemannianVolumeMeasure I M g) s
  have hsq : ‖negativeSmoothEmbedding C g s‖ ^ 2 ≤
      ((riemannianVolumeMeasure I M g) Set.univ).toReal * b ^ 2 := by
    rw [hn]
    calc
      _ ≤ ∫ _ : M, b ^ 2 ∂riemannianVolumeMeasure I M g :=
        integral_mono hi (integrable_const _) (fun y => (sq_le_sq₀ (norm_nonneg _) hb).mpr (hs y))
      _ = _ := by simp only [integral_const, smul_eq_mul, measureReal_def]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hb (Real.sqrt_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
  exact hsq.trans_eq (mul_comm _ _)

#check @originalNegativeSmoothL2_norm_le_constant
#print axioms originalNegativeSmoothL2_norm_le_constant

end IndexTheory.SpinCIndex.ProSmoothL2NormConsumer
