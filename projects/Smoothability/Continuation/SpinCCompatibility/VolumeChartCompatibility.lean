import Continuation.SpinCCompatibility.Donor.VolumeData
import Continuation.SpinCCompatibility.WeightedHaarCompatibility
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

/-! # Equality of the actual donor and accepted local Riemannian measures -/

noncomputable section
open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

namespace Smoothability.SpinSpinCCompatibility

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : DifferentialGeometry.SmoothRiemannianMetric I M)

local instance VolumeChartCompatibility_local_1
    : MeasurableSpace E := borel E
local instance VolumeChartCompatibility_local_2
    : BorelSpace E := ⟨rfl⟩
local instance VolumeChartCompatibility_local_3
    : MeasurableSpace M := borel M
local instance VolumeChartCompatibility_local_4
    : BorelSpace M := ⟨rfl⟩
/-- The same actual tangent metric, expressed as a model-space bilinear form in one chart. -/
def chartCoordinateBilin (a x : M) : LinearMap.BilinForm ℝ E :=
  (g.inner x).toBilinForm.comp
    ((trivializationAt E (TangentSpace I) a).symmL ℝ x).toLinearMap
    ((trivializationAt E (TangentSpace I) a).symmL ℝ x).toLinearMap

/-- The donor Gram matrix uses its actual chosen model basis. -/
theorem donorChartGram_eq (a x : M) :
    DifferentialGeometry.Tensor.Coordinates.chartGramMatrix g a x =
      LinearMap.BilinForm.toMatrix
        (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E)
        (chartCoordinateBilin g a x) := by
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply]
  rfl

/-- The accepted Gram matrix uses its own basis for the same coordinate bilinear form. -/
theorem acceptedChartGram_eq (a x : M) (hx : x ∈ (chartAt H a).source) :
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    Riemannian.Tensor.chartGramMatrix (I := I) a x =
      LinearMap.BilinForm.toMatrix (Module.finBasis ℝ E) (chartCoordinateBilin g a x) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hx' : x ∈ (trivializationAt E (TangentSpace I) a).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hx
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply, Riemannian.Tensor.chartGramMatrix_apply,
    Riemannian.Tensor.chartLocalFrame_apply_of_mem_chart_source a hx,
    Riemannian.Tensor.chartLocalFrame_apply_of_mem_chart_source a hx]
  simp only [Trivialization.basisAt, Module.Basis.map_apply,
    Trivialization.linearEquivAt_symm_apply]
  change g.inner x _ _ = g.inner x _ _
  exact congrArg₂ (fun u v => g.inner x u v)
    ((trivializationAt E (TangentSpace I) a).symmL_apply (R := ℝ) hx' _).symm
    ((trivializationAt E (TangentSpace I) a).symmL_apply (R := ℝ) hx' _).symm

/-- Coordinate measures agree after pairing each basis with its own Gram density. -/
theorem weightedChartMeasure_eq (a : M) :
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    ((DifferentialGeometry.Integral.Measure.modelHaar (E := E)).restrict
      (extChartAt I a).target).withDensity
        (fun y => ENNReal.ofReal
          (DifferentialGeometry.Integral.Measure.chartDensity g a ((extChartAt I a).symm y))) =
      ((Module.finBasis ℝ E).addHaar.restrict (extChartAt I a).target).withDensity
        (fun y => ENNReal.ofReal (TauCeti.chartVolumeDensity (I := I) a
          ((extChartAt I a).symm y))) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have h := weightedHaar_basis_independent (Module.finBasis ℝ E)
    (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E)
    (fun y => chartCoordinateBilin g a ((extChartAt I a).symm y)) (extChartAt I a).target
  change _ = ((Module.finBasis ℝ E).addHaar.restrict (extChartAt I a).target).withDensity
    (fun y => ENNReal.ofReal
      (Real.sqrt (LinearMap.BilinForm.toMatrix (Module.finBasis ℝ E)
        (chartCoordinateBilin g a ((extChartAt I a).symm y))).det)) at h
  simp only [DifferentialGeometry.Integral.Measure.modelHaar,
    DifferentialGeometry.Integral.Measure.chartDensity, donorChartGram_eq] at ⊢
  refine h.trans (withDensity_congr_ae ?_)
  filter_upwards [ae_restrict_mem (TauCeti.measurableSet_extChartAt_target a)] with y hy
  rw [TauCeti.chartVolumeDensity_def, acceptedChartGram_eq g a _]
  simpa only [extChartAt_source] using (extChartAt I a).map_target hy

/-- Public coordinate integration identifies the accepted chart measure with this map. -/
theorem acceptedChartMeasure_eq_map (a : M) :
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    Measure.map (extChartAt I a).symm
      (((Module.finBasis ℝ E).addHaar.restrict (extChartAt I a).target).withDensity
        (fun y => ENNReal.ofReal
          (TauCeti.chartVolumeDensity (I := I) a ((extChartAt I a).symm y)))) =
      TauCeti.chartRiemannianVolume (I := I) a := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let μ := (Module.finBasis ℝ E).addHaar.restrict (extChartAt I a).target
  let d : E → ℝ≥0∞ := fun y => ENNReal.ofReal
    (TauCeti.chartVolumeDensity (I := I) a ((extChartAt I a).symm y))
  have ht := TauCeti.measurableSet_extChartAt_target (I := I) a
  have he : AEMeasurable (extChartAt I a).symm μ :=
    (continuousOn_extChartAt_symm a).aemeasurable ht
  have hd : AEMeasurable d μ := by
    let : IsManifold I ((∞ : ℕ∞ω) + 1) M := by
      simpa using (inferInstance : IsManifold I ∞ M)
    apply ContinuousOn.aemeasurable _ ht
    apply ENNReal.continuous_ofReal.comp_continuousOn
    apply (TauCeti.contMDiffOn_chartVolumeDensity (I := I) (n := ∞) a).continuousOn.comp
      (continuousOn_extChartAt_symm a)
    intro y hy
    simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt I a).map_target hy
  apply Measure.ext_of_lintegral
  intro f hf
  have hfc : AEMeasurable (fun y => f ((extChartAt I a).symm y)) μ :=
    hf.comp_aemeasurable he
  rw [lintegral_map' hf.aemeasurable (he.mono_ac (withDensity_absolutelyContinuous μ d)),
    lintegral_withDensity_eq_lintegral_mul₀ hd hfc]
  have h := TauCeti.setLIntegral_chartRiemannianVolume (I := I) a MeasurableSet.univ f
  simpa only [μ, d, Pi.mul_apply, Measure.restrict_univ, Set.univ_inter,
    PartialEquiv.image_source_eq_target] using h.symm

/-- Equality of the literal donor chart measure and the accepted chart measure. -/
theorem donorChartMeasure_eq_accepted (a : M) :
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    DifferentialGeometry.Integral.Measure.chartLocalMeasure g a =
      TauCeti.chartRiemannianVolume (I := I) a := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  rw [DifferentialGeometry.Integral.Measure.chartLocalMeasure, weightedChartMeasure_eq g a]
  exact acceptedChartMeasure_eq_map g a

end Smoothability.SpinSpinCCompatibility
