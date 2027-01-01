import Continuation.DiracParametricVolume.LocalVolume
import Continuation.SpinCCompatibility.VolumeChartCompatibility

/-! The original metric volume satisfies the same genuine local parametric integration formula. -/
noncomputable section
open Bundle Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [LindelofSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- On a chart-contained measurable image, the original volume uses the actual raw density. -/
theorem riemannianVolume_lintegral_image_param (g : SmoothRiemannianMetric I M) (a : M)
    (Ψ : OpenPartialHomeomorph E M) (he : ContMDiffOn 𝓘(ℝ, E) I 1 Ψ Ψ.source)
    {B : Set E} (hB : MeasurableSet B) (hBs : B ⊆ Ψ.source)
    (hc : ∀ w ∈ B, Ψ w ∈ (chartAt H a).source)
    {F : M → ℝ≥0∞} (hF : Measurable F) :
    let _ : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    ∫⁻ x in Ψ '' B, F x ∂(TauCeti.riemannianVolume I M) =
      ∫⁻ w in B, ENNReal.ofReal (paramDensity g Ψ w) * F (Ψ w)
        ∂(modelHaar (E := E)) := by
  dsimp only
  let _ : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have hsub : Ψ '' B ⊆ (chartAt H a).source := by
    rintro _ ⟨w, hw, rfl⟩
    exact hc w hw
  rw [← Measure.restrict_restrict_of_subset hsub, TauCeti.riemannianVolume_restrict_source,
    ← Smoothability.SpinSpinCCompatibility.donorChartMeasure_eq_accepted g a]
  exact chartLocalMeasure_lintegral_image_param g a Ψ he hB hBs hc hF

/-- The measurable image's original volume is the integral of the unnormalized metric density. -/
theorem riemannianVolume_image_param (g : SmoothRiemannianMetric I M) (a : M)
    (Ψ : OpenPartialHomeomorph E M) (he : ContMDiffOn 𝓘(ℝ, E) I 1 Ψ Ψ.source)
    {B : Set E} (hB : MeasurableSet B) (hBs : B ⊆ Ψ.source)
    (hc : ∀ w ∈ B, Ψ w ∈ (chartAt H a).source) :
    let _ : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    TauCeti.riemannianVolume I M (Ψ '' B) =
      ∫⁻ w in B, ENNReal.ofReal (paramDensity g Ψ w) ∂(modelHaar (E := E)) := by
  dsimp only
  let _ : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  simpa only [setLIntegral_one, mul_one] using
    riemannianVolume_lintegral_image_param g a Ψ he hB hBs hc
      (F := fun _ => 1) measurable_const

end DifferentialGeometry.Integral.Measure
