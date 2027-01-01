import IndexTheory.Index.SpinorQuadraticH3Bound4
import IndexTheory.Index.RealJointDenseExtension
import IndexTheory.Index.MetricTwoFormH3WordReconstruction4
import IndexTheory.Index.SpinorFourthWordBounds4
import IndexTheory.Index.FiniteMixedProducts

noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
namespace IndexTheory.Index.Spin4.QuadraticH3Completion4
open QuadraticH3Bound4 QuadraticWordBounds4 MetricTwoFormH3WordReconstruction4
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Sobolev.Chart DifferentialGeometry.Integral.Measure
open MetricComplexTwoForm4 QuadraticPolarization4 QuadraticSmoothSection4
open HermitianSectionChartL2 HermitianSectionL2 WeakDirac4
open FiniteWordEmbeddings OrderedWordNorm FiniteMixedProducts
open scoped Manifold ContDiff Topology
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι} (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  [BoundarylessManifold I M] [CompactSpace M]
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

set_option backward.isDefEq.respectTransparency true in
private local instance inputNormedAddCommGroup : NormedAddCommGroup
    (HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) :=
  Submodule.normedAddCommGroup (HermitianSectionH4.h4Submodule
    (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)

private local instance inputSeminormedAddCommGroup : SeminormedAddCommGroup
    (HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) :=
  (inputNormedAddCommGroup g ρ a b ha hb).toSeminormedAddCommGroup

set_option backward.isDefEq.respectTransparency true in
private local instance inputComplexNormedSpace : NormedSpace ℂ (HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) :=
  (HermitianSectionH4.h4InnerProductSpace (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb).toNormedSpace
private local instance inputRealModule : Module ℝ (HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) :=
  Module.complexToReal (HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
private local instance inputRealNormedSpace : NormedSpace ℝ (HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) :=
  NormedSpace.restrictScalars ℝ ℂ (HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)

set_option backward.isDefEq.respectTransparency true in
private local instance outputNormedAddCommGroup : NormedAddCommGroup
    (HermitianSectionH3.H3 (F := C6) (V := (complexCore C).Fiber) I g ρ a b ha hb) :=
  Submodule.normedAddCommGroup (HermitianSectionH3.h3Submodule
    (F := C6) (V := (complexCore C).Fiber) I g ρ a b ha hb)

private local instance outputSeminormedAddCommGroup : SeminormedAddCommGroup
    (HermitianSectionH3.H3 (F := C6) (V := (complexCore C).Fiber) I g ρ a b ha hb) :=
  (outputNormedAddCommGroup g ρ a b ha hb).toSeminormedAddCommGroup

set_option backward.isDefEq.respectTransparency true in
private local instance outputComplexNormedSpace : NormedSpace ℂ (HermitianSectionH3.H3 (F := C6) (V := (complexCore C).Fiber) I g ρ a b ha hb) :=
  (HermitianSectionH3.h3InnerProductSpace (F := C6) (V := (complexCore C).Fiber) I g ρ a b ha hb).toNormedSpace
private local instance outputRealModule : Module ℝ (HermitianSectionH3.H3 (F := C6) (V := (complexCore C).Fiber) I g ρ a b ha hb) :=
  Module.complexToReal (HermitianSectionH3.H3 (F := C6) (V := (complexCore C).Fiber) I g ρ a b ha hb)
private local instance outputRealNormedSpace : NormedSpace ℝ (HermitianSectionH3.H3 (F := C6) (V := (complexCore C).Fiber) I g ρ a b ha hb) :=
  NormedSpace.restrictScalars ℝ ℂ (HermitianSectionH3.H3 (F := C6) (V := (complexCore C).Fiber) I g ρ a b ha hb)

private local instance inputScalarTower : IsScalarTower ℝ ℂ (HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) :=
  IsScalarTower.restrictScalars ℝ ℂ (HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
private local instance outputScalarTower : IsScalarTower ℝ ℂ (HermitianSectionH3.H3 (F := C6) (V := (complexCore C).Fiber) I g ρ a b ha hb) :=
  IsScalarTower.restrictScalars ℝ ℂ (HermitianSectionH3.H3 (F := C6) (V := (complexCore C).Fiber) I g ρ a b ha hb)
private local instance smoothInputRealModule : Module ℝ (PositiveSmoothL2 C g) :=
  Module.complexToReal (PositiveSmoothL2 C g)
private local instance smoothInputScalarTower : IsScalarTower ℝ ℂ (PositiveSmoothL2 C g) :=
  IsScalarTower.restrictScalars ℝ ℂ (PositiveSmoothL2 C g)
private local instance smoothOutputRealModule : Module ℝ (SmoothL2 (F := C6) (V := (complexCore C).Fiber) I (riemannianVolumeMeasure I M g)) :=
  Module.complexToReal (SmoothL2 (F := C6) (V := (complexCore C).Fiber) I (riemannianVolumeMeasure I M g))
private local instance smoothOutputScalarTower : IsScalarTower ℝ ℂ (SmoothL2 (F := C6) (V := (complexCore C).Fiber) I (riemannianVolumeMeasure I M g)) :=
  IsScalarTower.restrictScalars ℝ ℂ (SmoothL2 (F := C6) (V := (complexCore C).Fiber) I (riemannianVolumeMeasure I M g))

private def compose_output {S T U Z : Type*}
    [AddCommGroup S] [Module ℝ S] [AddCommGroup T] [Module ℝ T]
    [AddCommGroup U] [Module ℝ U] [AddCommGroup Z] [Module ℝ Z]
    (B : S →ₗ[ℝ] (T →ₗ[ℝ] U)) (e : U →ₗ[ℝ] Z) :
    S →ₗ[ℝ] (T →ₗ[ℝ] Z) where
  toFun s := e.comp (B s)
  map_add' := by intro s t; ext u; simp only [LinearMap.comp_apply,map_add,LinearMap.add_apply]
  map_smul' := by intro r s; ext t; simp only [LinearMap.comp_apply,map_smul,LinearMap.smul_apply,RingHom.id_apply]

/-- The original smooth polarization followed by the literal H3 graph embedding. -/
def smoothPolarizationH3 :=
  compose_output (polarizedLinear C g q hm hq)
    ((HermitianSectionH3.smoothEmbeddingH3 (F := C6) (V := (complexCore C).Fiber)
      I g ρ a b ha hb).restrictScalars ℝ)

private theorem symmetric_extension_generic {S X Z : Type*}
    [AddCommGroup S] [Module ℝ S]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (e : S →ₗ[ℝ] X) (he : DenseRange e) (B : X →L[ℝ] (X →L[ℝ] Z))
    (h : ∀ s t, B (e s) (e t) = B (e t) (e s)) : ∀ x y, B x y = B y x := by
  have hb : B = B.flip := RealJointDenseExtension.eq_of_dense e e he he B B.flip h
  intro x y
  exact congrArg (fun V : X →L[ℝ] (X →L[ℝ] Z) => V x y) hb

private theorem uniform_symmetric_extension {S X Z : Type*}
    [AddCommGroup S] [Module ℝ S]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (e : S →ₗ[ℝ] X) (he : DenseRange e) (b : S →ₗ[ℝ] (S →ₗ[ℝ] Z))
    (h : ∃ K : ℝ, 0 ≤ K ∧ ∀ s t, ‖b s t‖ ≤ K*‖e s‖*‖e t‖)
    (hs : ∀ s t, b s t = b t s) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃! B : X →L[ℝ] (X →L[ℝ] Z),
      (∀ s t, B (e s) (e t) = b s t) ∧ ‖B‖ ≤ K ∧ ∀ x y, B x y = B y x := by
  obtain ⟨K,hK,hb⟩ := h
  obtain ⟨B,hB,hu⟩ := RealJointDenseExtension.exists_unique_extension e e he he b K hK hb
  refine ⟨K,hK,B,⟨hB.1,hB.2,?_⟩,?_⟩
  · exact symmetric_extension_generic e he B (fun s t =>
      (hB.1 s t).trans ((hs s t).trans (hB.1 t s).symm))
  · intro D hD
    exact hu D ⟨hD.1,hD.2.1⟩

omit [BoundarylessManifold I M] in
private theorem smoothSymmetry (s t : PositiveSmoothL2 C g) :
    smoothPolarizationH3 g q hm hq ρ a b ha hb s t =
      smoothPolarizationH3 g q hm hq ρ a b ha hb t s := by
  have hs : polarized C g q hm hq s t = polarized C g q hm hq t s := by
    ext x
    exact (polarized_apply C g q hm hq s t x).trans
      ((polarization_symmetric ((toSection I (riemannianVolumeMeasure I M g) s) x) ((toSection I (riemannianVolumeMeasure I M g) t) x)).trans (polarized_apply C g q hm hq t s x).symm)
  exact congrArg (HermitianSectionH3.smoothEmbeddingH3 (F := C6) (V := (complexCore C).Fiber)
    I g ρ a b ha hb) hs

/-- Proof-valued inference preserves the actual original H4/H3 types, the one
uniform bound, both original smooth slots, uniqueness and completed symmetry. -/
abbrev exists_unique_polarizationH3
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι} (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  [BoundarylessManifold I M] [CompactSpace M]
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j))) :=
  @uniform_symmetric_extension (PositiveSmoothL2 C g)
    (HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) (HermitianSectionH3.H3 (F := C6) (V := (complexCore C).Fiber) I g ρ a b ha hb)
    (HermitianSectionL2.smoothL2AddCommGroup (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I (riemannianVolumeMeasure I M g)) (smoothInputRealModule g)
    (inputNormedAddCommGroup g ρ a b ha hb) (inputRealNormedSpace g ρ a b ha hb)
    (outputNormedAddCommGroup g ρ a b ha hb) (outputRealNormedSpace g ρ a b ha hb)
    (HermitianSectionH3.h3Complete (F := C6) (V := (complexCore C).Fiber) I g ρ a b ha hb)
    ((HermitianSectionH4.smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb).restrictScalars ℝ)
    (HermitianSectionH4.denseRange_smoothEmbeddingH4 (F := positiveSpinors)
      (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (smoothPolarizationH3 g q hm hq ρ a b ha hb)
    (exists_smooth_polarized_H3_bound (C := C) g q hm hq ρ a b ha hb)
    (smoothSymmetry g q hm hq ρ a b ha hb)

end IndexTheory.Index.Spin4.QuadraticH3Completion4
