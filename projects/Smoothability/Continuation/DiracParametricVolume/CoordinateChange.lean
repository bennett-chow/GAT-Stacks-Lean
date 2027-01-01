import Continuation.DiracParametricVolume.JacobianDensity
import Mathlib.MeasureTheory.Function.Jacobian

/-! Actual coordinate change of variables with the original parametric metric density. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [FiniteDimensional ℝ E] in
private theorem coordinate_differentiableAt (a : M) (Ψ : OpenPartialHomeomorph E M)
    (he : ContMDiffOn 𝓘(ℝ, E) I 1 Ψ Ψ.source) {w : E} (hw : w ∈ Ψ.source)
    (hc : Ψ w ∈ (chartAt H a).source) :
    DifferentiableAt ℝ (fun v => extChartAt I a (Ψ v)) w := by
  have hd := (he.contMDiffAt (Ψ.open_source.mem_nhds hw)).mdifferentiableAt one_ne_zero
  exact ((mdifferentiableAt_extChartAt (I := I) (x := a) hc).comp w hd).differentiableAt

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem coordinate_injOn (a : M) (Ψ : OpenPartialHomeomorph E M) {B : Set E}
    (hBs : B ⊆ Ψ.source) (hc : ∀ w ∈ B, Ψ w ∈ (chartAt H a).source) :
    InjOn (fun w => extChartAt I a (Ψ w)) B := by
  intro v hv w hw h
  apply Ψ.injOn (hBs hv) (hBs hw)
  exact (extChartAt I a).injOn (by simpa only [extChartAt_source] using hc v hv)
    (by simpa only [extChartAt_source] using hc w hw) h

/-- A measurable source subset has a measurable image in the actual preferred chart. -/
theorem measurableSet_coordinate_image (a : M) (Ψ : OpenPartialHomeomorph E M)
    (he : ContMDiffOn 𝓘(ℝ, E) I 1 Ψ Ψ.source) {B : Set E} (hB : MeasurableSet B)
    (hBs : B ⊆ Ψ.source) (hc : ∀ w ∈ B, Ψ w ∈ (chartAt H a).source) :
    MeasurableSet ((fun w => extChartAt I a (Ψ w)) '' B) :=
  measurable_image_of_fderivWithin hB
    (fun w hw => (coordinate_differentiableAt a Ψ he
      (hBs hw) (hc w hw)).hasFDerivAt.hasFDerivWithinAt) (coordinate_injOn a Ψ hBs hc)

/-- Euclidean change of variables produces the unchanged raw metric density, with its own Haar. -/
theorem lintegral_coordinate_image_paramDensity (g : SmoothRiemannianMetric I M)
    (a : M) (Ψ : OpenPartialHomeomorph E M)
    (he : ContMDiffOn 𝓘(ℝ, E) I 1 Ψ Ψ.source) {B : Set E} (hB : MeasurableSet B)
    (hBs : B ⊆ Ψ.source) (hc : ∀ w ∈ B, Ψ w ∈ (chartAt H a).source)
    (F : M → ℝ≥0∞) :
    ∫⁻ y in (fun w => extChartAt I a (Ψ w)) '' B,
      ENNReal.ofReal (chartDensity g a ((extChartAt I a).symm y)) *
        F ((extChartAt I a).symm y) ∂(modelHaar (E := E)) =
      ∫⁻ w in B, ENNReal.ofReal (paramDensity g Ψ w) * F (Ψ w)
        ∂(modelHaar (E := E)) := by
  let _ : Measure.IsAddHaarMeasure (modelHaar (E := E)) := by
    unfold modelHaar
    infer_instance
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul (μ := modelHaar (E := E)) hB
    (fun w hw => (coordinate_differentiableAt a Ψ he
      (hBs hw) (hc w hw)).hasFDerivAt.hasFDerivWithinAt) (coordinate_injOn a Ψ hBs hc)]
  apply setLIntegral_congr_fun hB
  intro w hw
  have hsource : Ψ w ∈ (extChartAt I a).source := by
    simpa only [extChartAt_source] using hc w hw
  dsimp only
  rw [(extChartAt I a).left_inv hsource, ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _)]
  rw [← paramDensity_eq_abs_det_mul_chartDensity_of_mdifferentiableAt g Ψ
    ((he.contMDiffAt (Ψ.open_source.mem_nhds (hBs hw))).mdifferentiableAt one_ne_zero) a
    (by simpa only [TangentBundle.trivializationAt_baseSet] using hc w hw)]

end DifferentialGeometry.Integral.Measure
