import Continuation.SpinCCompatibility.Analysis.ReverseChartEnergy

/-! # Uniform L2 comparison on a compact chart for the actual donor volume -/
noncomputable section
namespace IndexTheory.Index.HermitianSectionChartReconstruction
open Bundle MeasureTheory Set
open HermitianSectionChartL2 DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [SecondCountableTopology F]
  [T2Space M] [CompactSpace M] [IsManifold I ∞ M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem exists_eLpNorm_le_pushed (g : SmoothRiemannianMetric I M)
    (a : M) {K : Set M} (hK : IsCompact K) (hKa : K ⊆ (chartAt H a).source) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : M → F,
      ContMDiff I 𝓘(ℝ, F) ∞ u → tsupport u ⊆ K →
      eLpNorm u 2 (Integral.Measure.riemannianVolumeMeasure I M g) ≤
        ENNReal.ofReal C * eLpNorm (pushed I a u) 2 volume := by
  obtain ⟨B, hB, hb⟩ := exists_lintegral_enorm_sq_le_pushed (F := F) I g a hK hKa
  refine ⟨B ^ (1 / (2 : ℝ)), Real.rpow_pos_of_pos hB _, ?_⟩
  intro u hu huK
  have hp := (pushed_memLp I a hK hKa huK hu).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
    hu.continuous.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hp]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  calc
    _ ≤ (ENNReal.ofReal B * ∫⁻ y, ‖pushed I a u y‖ₑ ^ 2 ∂volume) ^ (1 / (2 : ℝ)) :=
      ENNReal.rpow_le_rpow (hb u huK) (by positivity)
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ← ENNReal.ofReal_rpow_of_pos hB]

end IndexTheory.Index.HermitianSectionChartReconstruction
