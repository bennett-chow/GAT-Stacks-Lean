import IndexTheory.Index.MetricCotangentH4Real
import IndexTheory.Index.HermitianH3ActualContinuousChart
import Mathlib.Tactic.Linter

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency true
namespace IndexTheory.Index.CovectorH4ChartReality4
open Bundle Set Filter MeasureTheory Manifold
open MetricComplexCotangent HermitianSectionChartL2 HermitianSectionL2
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open MetricCotangentH1Real
open scoped Manifold ContDiff Topology BoundedContinuousFunction
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ R4))

private theorem fixed_of_eq (z w : C4) (h : z = w) (hw : modelConjugation w = w) :
    modelConjugation z = z :=
  (congrArg modelConjugation h).trans (hw.trans h.symm)

private theorem dense_fixed_values {S X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    (e : S → X) (he : DenseRange e) (T : X → (E →ᵇ C4)) (hT : Continuous T)
    (hs : ∀ s y, modelConjugation (T (e s) y) = T (e s) y) :
    ∀ u y, modelConjugation (T u y) = T u y := by
  intro u y
  apply isClosed_property he (isClosed_eq
    (modelConjugation.continuous.comp ((continuous_eval_const y).comp hT))
    ((continuous_eval_const y).comp hT))
  exact fun s => hs s y

private theorem ae_same_fixed (T : EuStd →ᵇ C4) (α : EuStd → C4)
    (hα : Continuous α) (hAE : α =ᵐ[volume] (T : EuStd → C4))
    (hT : ∀ y, modelConjugation (T y) = T y) :
    ∀ y, modelConjugation (α y) = α y := by
  have heq := Measure.eq_of_ae_eq (μ := volume) hAE hα T.continuous
  intro y
  exact fixed_of_eq _ _ (congrFun heq y) (hT y)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  {g : SmoothRiemannianMetric I M} {ι : Type*} (Q : MetricCoframeCover g ι)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable {J : Type*} [Fintype J] (ρ : SmoothPartitionOfUnity J I M Set.univ)
  (a b : J → M) (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet)
private local instance coefficientH4Group : NormedAddCommGroup
    (HermitianSectionH4.H4 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb) :=
  Submodule.normedAddCommGroup (HermitianSectionH4.h4Submodule
    (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
private local instance coefficientH4Space : NormedSpace ℂ
    (HermitianSectionH4.H4 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb) :=
  (HermitianSectionH4.h4InnerProductSpace
    (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb).toNormedSpace
private local instance coefficientH3Space : NormedSpace ℂ
    (HermitianSectionH3.H3 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb) :=
  (HermitianSectionH3.h3InnerProductSpace
    (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb).toNormedSpace

omit [I.Boundaryless] [T2Space M] [CompactSpace M] in
private theorem smooth_real_chart (c d : M) {η : M → ℝ}
    (hd : tsupport η ⊆ (trivializationAt C4 Q.complexCore.Fiber d).baseSet)
    (β : Spin4.VariationWeitzenbock4.SmoothRealOneForm (I := I) (M := M)) (y : EuStd) :
    modelConjugation (chartCoordinatesLinear I c d η (Q.fromRealForm β) y) =
      chartCoordinatesLinear I c d η (Q.fromRealForm β) y := by
  have hc := congrFun (chartCoordinates_conjugate Q c d hd (Q.fromRealForm β)) y
  have he := congrArg (fun s : ContMDiffSection I C4 ∞ Q.complexCore.Fiber =>
    chartCoordinatesLinear I c d η s y) (Q.realSmoothEquiv β).property
  exact hc.symm.trans he

/-- Actual fixed-real H4 inputs have fixed-real values under the SAME chosen
continuous chart, at every Euclidean point including its exterior zero. -/
theorem chosen_chart_real
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [I.Boundaryless] [T2Space M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {ι : Type*} (Q : MetricCoframeCover g ι)
    {J : Type*} [Fintype J] (ρ : SmoothPartitionOfUnity J I M Set.univ)
    (a b : J → M) (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet)
    (c d : M) {η : M → ℝ} (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
    (hc : tsupport η ⊆ (chartAt H c).source)
    (hd : tsupport η ⊆ (trivializationAt C4 Q.complexCore.Fiber d).baseSet) :
    let target := HermitianH3ActualContinuousChart.exists_actual_continuous_chart
      (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb c d hη hc hd (by simp)
    ∀ β : MetricCotangentH4Real.realH4Subspace Q ρ a b ha hb, ∀ y,
      modelConjugation (target.choose_spec.2.choose
        (HermitianSectionH4.toH3 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb β.1) y) =
      target.choose_spec.2.choose
        (HermitianSectionH4.toH3 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb β.1) y := by
  intro target
  let T := target.choose_spec.2.choose
  let lower := HermitianSectionH4.toH3 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb
  apply dense_fixed_values (MetricCotangentH4Real.realSmoothH4 Q ρ a b ha hb)
    (MetricCotangentH4Real.denseRange_realSmoothH4 Q ρ a b ha hb)
    (fun β => T (lower β.1))
    ((T.continuous.comp lower.continuous).comp continuous_subtype_val)
  intro β y
  have ht := target.choose_spec.2.choose_spec.1.1 (Q.fromRealForm β) y
  exact fixed_of_eq _ _ ht (smooth_real_chart Q c d hd β y)

/-- The SAME continuous faithful original-real-H4 chart witness is pointwise real. -/
theorem continuous_representative_real
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [I.Boundaryless] [T2Space M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {ι : Type*} (Q : MetricCoframeCover g ι)
    {J : Type*} [Fintype J] (ρ : SmoothPartitionOfUnity J I M Set.univ)
    (a b : J → M) (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet)
    (c d : M) {η : M → ℝ}
    (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
    (hc : tsupport η ⊆ (chartAt H c).source)
    (hd : tsupport η ⊆ (trivializationAt C4 Q.complexCore.Fiber d).baseSet)
    (β : MetricCotangentH4Real.realH4Subspace Q ρ a b ha hb)
    (α : EuStd → C4) (hα : Continuous α)
    (hAE : α =ᵐ[volume]
      (chartL2 (F := C4) (V := Q.complexCore.Fiber) I g c d hη hc hd
        (HermitianSectionH4.inclusion (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb β.1) : EuStd → C4)) :
    ∀ y, modelConjugation (α y) = α y := by
  let target := HermitianH3ActualContinuousChart.exists_actual_continuous_chart
    (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb c d hη hc hd (by simp)
  let Tu := target.choose_spec.2.choose
    (HermitianSectionH4.toH3 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb β.1)
  have hT := target.choose_spec.2.choose_spec.1.2.1
    (HermitianSectionH4.toH3 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb β.1)
  have hreal := chosen_chart_real Q ρ a b ha hb c d hη hc hd β
  exact ae_same_fixed Tu α hα (hAE.trans hT.symm) hreal

end IndexTheory.Index.CovectorH4ChartReality4
