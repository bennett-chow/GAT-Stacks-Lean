import Continuation.DiracParametricVolume.GlobalVolume
import Continuation.DiracParametricVolume.DensityContinuity

/-! Integration on the entire actual parameter target with the original metric volume. -/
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

/-- Nonnegative integration across an entire actual C¹ partial parameterization. -/
theorem lintegral_riemannianVolume_param (g : SmoothRiemannianMetric I M)
    (Ψ : OpenPartialHomeomorph E M) (he : ContMDiffOn 𝓘(ℝ, E) I 1 Ψ Ψ.source)
    {F : M → ℝ≥0∞} (hF : Measurable F) :
    let _ : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    ∫⁻ x in Ψ.target, F x ∂(TauCeti.riemannianVolume I M) =
      ∫⁻ w in Ψ.source, ENNReal.ofReal (paramDensity g Ψ w) * F (Ψ w)
        ∂(modelHaar (E := E)) := by
  dsimp only
  let _ : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let μ := (modelHaar (E := E)).restrict Ψ.source
  let d : E → ℝ≥0∞ := fun w => ENNReal.ofReal (paramDensity g Ψ w)
  have hΨ : AEMeasurable Ψ μ :=
    Ψ.continuousOn.aemeasurable Ψ.open_source.measurableSet
  have hd : AEMeasurable d μ :=
    (ENNReal.continuous_ofReal.comp_continuousOn
      (continuousOn_paramDensity g Ψ.open_source he)).aemeasurable Ψ.open_source.measurableSet
  rw [← map_paramDensity_eq_riemannianVolume g Ψ he]
  rw [lintegral_map' hF.aemeasurable
    (hΨ.mono_ac (withDensity_absolutelyContinuous μ d))]
  exact lintegral_withDensity_eq_lintegral_mul₀ hd
    (show AEMeasurable (fun w => F (Ψ w)) μ from hF.comp_aemeasurable hΨ)

end DifferentialGeometry.Integral.Measure
