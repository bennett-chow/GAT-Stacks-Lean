import IndexTheory.Index.DenseComplexClassicalExtension
import IndexTheory.Index.HermitianFiniteDerivativeSup
import IndexTheory.Index.HermitianH3ActualContinuousChart
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency true
namespace IndexTheory.Index.HermitianDefiningClassicalJets
open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open HermitianSectionL2 HermitianSectionChartL2
open scoped Manifold ContDiff Topology ENNReal BoundedContinuousFunction
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [∀ x, Module ℝ (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M] [T2Space M] [UnitaryAtlas F V]
  [SecondCountableTopology F] [CompleteSpace F]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance volumeOpenPositive (g : SmoothRiemannianMetric I M) :
    (riemannianVolumeMeasure I M g).IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
variable (g : SmoothRiemannianMetric I M) {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt F V (b j)).baseSet)

private local instance originalH4Group : NormedAddCommGroup
    (HermitianSectionH4.H4 (F := F) (V := V) I g ρ a b ha hb) :=
  Submodule.normedAddCommGroup (HermitianSectionH4.h4Submodule
    (F := F) (V := V) I g ρ a b ha hb)

private local instance originalH4Space : NormedSpace ℂ
    (HermitianSectionH4.H4 (F := F) (V := V) I g ρ a b ha hb) :=
  (HermitianSectionH4.h4InnerProductSpace (F := F) (V := V) I g ρ a b ha hb).toNormedSpace
private local instance originalH5Group : NormedAddCommGroup
    (HermitianSectionH5.H5 (F := F) (V := V) I g ρ a b ha hb) :=
  HermitianSectionH5.h5NormedAddCommGroup (F := F) (V := V) I g ρ a b ha hb
private local instance originalH5Space : NormedSpace ℂ
    (HermitianSectionH5.H5 (F := F) (V := V) I g ρ a b ha hb) :=
  HermitianSectionH5.h5NormedSpace (F := F) (V := V) I g ρ a b ha hb

/-- A genuine C1 representative of a defining chart on the ORIGINAL H4.
Its value agrees AE with the original global L2 inclusion and chart map.
The derivative map is constructed from actual fourth-jet graph estimates. -/
theorem exists_original_H4_value_firstJet
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [∀ x, Module ℝ (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M] [T2Space M] [UnitaryAtlas F V]
  [SecondCountableTopology F] [CompleteSpace F]
  (g : SmoothRiemannianMetric I M) {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt F V (b j)).baseSet)

    (hdim : Module.finrank ℝ E = 4) (j : J) :
    ∃ (T : HermitianSectionH4.H4 (F := F) (V := V) I g ρ a b ha hb → ((EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) →ᵇ F))
      (T₁ : HermitianSectionH4.H4 (F := F) (V := V) I g ρ a b ha hb →L[ℂ]
        ((EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) →ᵇ ((EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) →L[ℝ] F))),
      Continuous T ∧
      (∀ s x, T (HermitianSectionH4.smoothEmbeddingH4 (F := F) (V := V)
        I g ρ a b ha hb s) x = chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection I _ s) x) ∧
      (∀ s x, T₁ (HermitianSectionH4.smoothEmbeddingH4 (F := F) (V := V)
        I g ρ a b ha hb s) x = fderiv ℝ
          (chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection I _ s)) x) ∧
      ∀ u, ContDiff ℝ 1 (T u) ∧
        (∀ x, HasFDerivAt (T u) (T₁ u x) x) ∧
        (T u : (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) → F) =ᵐ[volume]
          (chartL2 (F := F) (V := V) I g (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
            (HermitianSectionH4.inclusion (F := F) (V := V) I g ρ a b ha hb u) : (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) → F) := by
  have hc0 := HermitianH3ActualContinuousChart.exists_actual_continuous_chart
    (F := F) (V := V) I g ρ a b ha hb (a j) (b j) (ρ j).contMDiff (ha j) (hb j) hdim
  let T3 := hc0.choose_spec.2.choose
  have hT3 := hc0.choose_spec.2.choose_spec.1
  let T : HermitianSectionH4.H4 (F := F) (V := V) I g ρ a b ha hb → ((EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) →ᵇ F) :=
    fun u => T3 (HermitianSectionH4.toH3 (F := F) (V := V) I g ρ a b ha hb u)
  have hT : Continuous T := T3.continuous.comp
    (HermitianSectionH4.toH3 (F := F) (V := V) I g ρ a b ha hb).continuous
  have hTs (s) (x) : T (HermitianSectionH4.smoothEmbeddingH4 (F := F) (V := V)
      I g ρ a b ha hb s) x = chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection I _ s) x :=
    hT3.1 s x
  let cs : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g) →ₗ[ℂ] ((EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) → F) :=
    { toFun s := chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection I _ s)
      map_add' := fun s t => (chartCoordinatesLinear I (a j) (b j) (ρ j)).map_add _ _
      map_smul' := fun z s => (chartCoordinatesLinear I (a j) (b j) (ρ j)).map_smul z _ }
  have hbnd := HermitianFiniteDerivativeSup.exists_defining_firstOperator_sup_le_H4
    (F := F) (V := V) I g ρ a b ha hb hdim j
  have hreg := DenseComplexClassicalExtension.exists_C1_derivative_extension
    (HermitianSectionH4.smoothEmbeddingH4 (F := F) (V := V) I g ρ a b ha hb)
    (HermitianSectionH4.denseRange_smoothEmbeddingH4 (F := F) (V := V) I g ρ a b ha hb)
    cs (fun s => chartCoordinates_contDiff I (a j) (b j) (ρ j).contMDiff (ha j) (hb j) (toSection I _ s))
    T hT hTs hbnd.choose_spec.1 hbnd.choose_spec.2
  obtain ⟨T₁,hT₁s,_,hClass⟩ := hreg
  exact ⟨T,T₁,hT,hTs,hT₁s,fun u =>
    ⟨(hClass u).1,(hClass u).2,
      hT3.2.1 (HermitianSectionH4.toH3 (F := F) (V := V) I g ρ a b ha hb u)⟩⟩

/-- A genuine C2 defining-chart representative on the ORIGINAL H5.
One original smooth density supplies both derivative levels; all value
identifications use the original L2 inclusion. No elliptic gain is a premise. -/
theorem exists_original_H5_value_firstJet
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [∀ x, Module ℝ (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M] [T2Space M] [UnitaryAtlas F V]
  [SecondCountableTopology F] [CompleteSpace F]
  (g : SmoothRiemannianMetric I M) {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt F V (b j)).baseSet)

    (hdim : Module.finrank ℝ E = 4) (j : J) :
    ∃ (T : HermitianSectionH5.H5 (F := F) (V := V) I g ρ a b ha hb → ((EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) →ᵇ F))
      (T₁ : HermitianSectionH5.H5 (F := F) (V := V) I g ρ a b ha hb →L[ℂ]
        ((EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) →ᵇ ((EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) →L[ℝ] F))),
      Continuous T ∧
      (∀ s x, T (HermitianSectionH5.smoothEmbeddingH5 (F := F) (V := V)
        I g ρ a b ha hb s) x = chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection I _ s) x) ∧
      (∀ s x, T₁ (HermitianSectionH5.smoothEmbeddingH5 (F := F) (V := V)
        I g ρ a b ha hb s) x = fderiv ℝ
          (chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection I _ s)) x) ∧
      ∀ u, ContDiff ℝ 2 (T u) ∧
        (∀ x, HasFDerivAt (T u) (T₁ u x) x) ∧
        (T u : (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) → F) =ᵐ[volume]
          (chartL2 (F := F) (V := V) I g (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
            (HermitianSectionH5.inclusion (F := F) (V := V) I g ρ a b ha hb u) : (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) → F) := by
  have hc0 := HermitianH3ActualContinuousChart.exists_actual_continuous_chart
    (F := F) (V := V) I g ρ a b ha hb (a j) (b j) (ρ j).contMDiff (ha j) (hb j) hdim
  let T3 := hc0.choose_spec.2.choose
  have hT3 := hc0.choose_spec.2.choose_spec.1
  let lower := (HermitianSectionH4.toH3 (F := F) (V := V) I g ρ a b ha hb).comp
    (HermitianSectionH5.toH4 (F := F) (V := V) I g ρ a b ha hb)
  let T : HermitianSectionH5.H5 (F := F) (V := V) I g ρ a b ha hb → ((EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) →ᵇ F) :=
    fun u => T3 (lower u)
  have hT : Continuous T := T3.continuous.comp lower.continuous
  have hTs (s) (x) : T (HermitianSectionH5.smoothEmbeddingH5 (F := F) (V := V)
      I g ρ a b ha hb s) x = chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection I _ s) x :=
    hT3.1 s x
  let cs : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g) →ₗ[ℂ] ((EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) → F) :=
    { toFun s := chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection I _ s)
      map_add' := fun s t => (chartCoordinatesLinear I (a j) (b j) (ρ j)).map_add _ _
      map_smul' := fun z s => (chartCoordinatesLinear I (a j) (b j) (ρ j)).map_smul z _ }
  have hbnd₁ := HermitianFiniteDerivativeSup.exists_defining_firstOperator_sup_le_H4
    (F := F) (V := V) I g ρ a b ha hb hdim j
  have hbnd₂ := HermitianFiniteDerivativeSup.exists_defining_secondOperator_sup_le_H5
    (F := F) (V := V) I g ρ a b ha hb hdim j
  have hfirst (s) (x) : ‖fderiv ℝ (cs s) x‖ ≤
      hbnd₁.choose * ‖HermitianSectionH5.smoothEmbeddingH5 (F := F) (V := V) I g ρ a b ha hb s‖ :=
    (hbnd₁.choose_spec.2 s x).trans (mul_le_mul_of_nonneg_left
      (HermitianSectionH5.toH4_norm_le (F := F) (V := V) I g ρ a b ha hb
        (HermitianSectionH5.smoothEmbeddingH5 (F := F) (V := V) I g ρ a b ha hb s)) hbnd₁.choose_spec.1)
  have hreg := DenseComplexClassicalExtension.exists_C2_derivative_extensions
    (HermitianSectionH5.smoothEmbeddingH5 (F := F) (V := V) I g ρ a b ha hb)
    (HermitianSectionH5.denseRange_smoothEmbeddingH5 (F := F) (V := V) I g ρ a b ha hb)
    cs (fun s => chartCoordinates_contDiff I (a j) (b j) (ρ j).contMDiff (ha j) (hb j) (toSection I _ s))
    T hT hTs hbnd₁.choose_spec.1 hbnd₂.choose_spec.1 hfirst hbnd₂.choose_spec.2
  obtain ⟨T₁,_,hT₁s,_,_,_,hClass⟩ := hreg
  exact ⟨T,T₁,hT,hTs,hT₁s,fun u =>
    ⟨(hClass u).1,(hClass u).2.1,hT3.2.1 (lower u)⟩⟩

end IndexTheory.Index.HermitianDefiningClassicalJets
#lint- only unusedArguments simpNF synTaut
