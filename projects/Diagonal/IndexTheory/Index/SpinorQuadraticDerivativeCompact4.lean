import IndexTheory.Index.SpinorQuadraticFixedH3Bound4
import IndexTheory.Index.SpinorQuadraticCompletedRange4
import IndexTheory.Index.HermitianSectionH4Rellich
import Mathlib.Analysis.Normed.Operator.Extend

noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
namespace IndexTheory.Index.Spin4.QuadraticDerivativeCompact4
open Set
private local instance subspaceModule {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] (R : Submodule ℝ Z) : Module ℝ R := Submodule.module' R
private local instance subspaceNormedSpace {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] (R : Submodule ℝ Z) : NormedSpace ℝ R := Submodule.normedSpace R

/-- A bounded smooth slot extends over the lower original space; closed range
and compact inclusion give compactness of the full continuous bilinear family.
The scalar field is real throughout. No norm on the dense source is required. -/
private theorem compact_of_smooth_bound
    {S X Y Z : Type*} [AddCommGroup S] [Module ℝ S]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (e₃ : S →ₗ[ℝ] Y) (h₃ : DenseRange e₃)
    (e₄ : S → X) (h₄ : DenseRange e₄)
    (j : X → Y) (hjc : Continuous j) (hj : IsCompactOperator j)
    (he : ∀ s, j (e₄ s) = e₃ s)
    (R : Submodule ℝ Z) (hR : IsClosed (R : Set Z))
    (f : S → S →ₗ[ℝ] Z)
    (hfR : ∀ s t, f s t ∈ R)
    (hf : ∀ s, ∃ K : ℝ, ∀ t, ‖f s t‖ ≤ K * ‖e₃ t‖)
    (B : X →L[ℝ] (X →L[ℝ] R))
    (hB : ∀ s t, (B (e₄ s) (e₄ t) : Z) = f s t) :
    (∀ s, ∃ M : Y →L[ℝ] R,
      (∀ t, (M (e₃ t) : Z) = f s t) ∧ ∀ x, B (e₄ s) x = M (j x)) ∧
    ∀ x, IsCompactOperator (B x) := by
  let : CompleteSpace R := hR.isComplete.completeSpace_coe
  have hfactor (s : S) : ∃ M : Y →L[ℝ] R,
      (∀ t, (M (e₃ t) : Z) = f s t) ∧ ∀ x, B (e₄ s) x = M (j x) := by
    let A : Y →L[ℝ] Z := (f s).extendOfNorm e₃
    have hA (t : S) : A (e₃ t) = f s t := LinearMap.extendOfNorm_eq h₃ (hf s) t
    have hmem : ∀ y, A y ∈ R := isClosed_property h₃ (hR.preimage A.continuous)
      (fun t => (hA t).symm ▸ hfR s t)
    let M : Y →L[ℝ] R := A.codRestrict R hmem
    refine ⟨M,hA,?_⟩
    apply isClosed_property h₄ (isClosed_eq (B (e₄ s)).continuous (M.continuous.comp hjc))
    intro t
    apply Subtype.ext
    exact (hB s t).trans ((hA t).symm.trans (congrArg A (he t).symm))
  refine ⟨hfactor,?_⟩
  apply isClosed_property h₄ (isClosed_setOfPred_isCompactOperator.preimage B.continuous)
  intro s
  obtain ⟨M,_,hM⟩ := hfactor s
  change IsCompactOperator (B (e₄ s))
  have heq : (B (e₄ s) : X → R) = M ∘ j := funext hM
  rw [heq]
  exact hj.continuous_comp M.continuous


private abbrev compact_of_chosen_smooth_bound
    {S X Y Z : Type*} [AddCommGroup S] [Module ℝ S]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (e₃ : S →ₗ[ℝ] Y) (h₃ : DenseRange e₃)
    (e₄ : S → X) (h₄ : DenseRange e₄)
    (j : X → Y) (hjc : Continuous j) (hj : IsCompactOperator j)
    (he : ∀ s, j (e₄ s) = e₃ s)
    (R : Submodule ℝ Z) (hR : IsClosed (R : Set Z))
    (f : S → S →ₗ[ℝ] Z)
    (hfR : ∀ s t, f s t ∈ R)
    (hf : ∀ s, ∃ K : ℝ, ∀ t, ‖f s t‖ ≤ K * ‖e₃ t‖)
    (h : ∃ K : ℝ, 0 ≤ K ∧ ∃! B : X →L[ℝ] (X →L[ℝ] R),
      (∀ s t, (B (e₄ s) (e₄ t) : Z) = f s t) ∧ ‖B‖ ≤ K ∧ ∀ x y, B x y = B y x) :=
  compact_of_smooth_bound e₃ h₃ e₄ h₄ j hjc hj he R hR f hfR hf
    h.choose_spec.2.choose h.choose_spec.2.choose_spec.1.1

open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Sobolev.Chart DifferentialGeometry.Integral.Measure
open MetricComplexTwoForm4 QuadraticPolarization4 QuadraticSmoothSection4
open HermitianSectionChartL2 HermitianSectionL2 WeakDirac4
open scoped Manifold ContDiff Topology
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
private local instance : NeZero (Module.finrank ℝ E4) := ⟨by simp⟩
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
private local instance lowerNormedAddCommGroup : NormedAddCommGroup
    (HermitianSectionH3.H3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) :=
  Submodule.normedAddCommGroup (HermitianSectionH3.h3Submodule
    (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
set_option backward.isDefEq.respectTransparency true in
private local instance lowerComplexNormedSpace : NormedSpace ℂ
    (HermitianSectionH3.H3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) :=
  (HermitianSectionH3.h3InnerProductSpace (F := positiveSpinors) (V := C.positiveCore.Fiber)
    I g ρ a b ha hb).toNormedSpace
private local instance lowerRealModule : Module ℝ
    (HermitianSectionH3.H3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) :=
  Module.complexToReal _
private local instance lowerRealNormedSpace : NormedSpace ℝ
    (HermitianSectionH3.H3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) :=
  NormedSpace.restrictScalars ℝ ℂ _
private local instance smoothRealModule : Module ℝ (PositiveSmoothL2 C g) :=
  Module.complexToReal _

/-- Actual fixed-smooth H3 factorization and compactness of every slot of the
SAME selected closed original-H4 quadratic polarization. All analytic and
range premises of the ordinary helper are discharged on the original carriers. -/
abbrev factorization_and_compactness :=
  @compact_of_chosen_smooth_bound (PositiveSmoothL2 C g)
    (HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (HermitianSectionH3.H3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (HermitianSectionH3.H3 (F := C6) (V := (complexCore C).Fiber) I g ρ a b ha hb)
    (HermitianSectionL2.smoothL2AddCommGroup (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I (riemannianVolumeMeasure I M g)) (smoothRealModule g)
    (QuadraticAmbientStructure4.inputNormedAddCommGroup g ρ a b ha hb) (QuadraticAmbientStructure4.inputRealNormedSpace g ρ a b ha hb)
    (lowerNormedAddCommGroup g ρ a b ha hb) (lowerRealNormedSpace g ρ a b ha hb)
    (QuadraticAmbientStructure4.outputNormedAddCommGroup g ρ a b ha hb) (QuadraticAmbientStructure4.outputRealNormedSpace g ρ a b ha hb)
    (HermitianSectionH3.h3Complete (F := C6) (V := (complexCore C).Fiber) I g ρ a b ha hb)
    ((HermitianSectionH3.smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I g ρ a b ha hb).restrictScalars ℝ)
    (HermitianSectionH3.denseRange_smoothEmbeddingH3 (F := positiveSpinors)
      (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (HermitianSectionH4.smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I g ρ a b ha hb)
    (HermitianSectionH4.denseRange_smoothEmbeddingH4 (F := positiveSpinors)
      (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (HermitianSectionH4.toH3 (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I g ρ a b ha hb)
    (HermitianSectionH4.toH3 (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I g ρ a b ha hb).continuous
    (HermitianSectionH4Rellich.isCompactOperator_toH3 (F := positiveSpinors)
      (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (HermitianSectionH4.toH3_smoothEmbedding (F := positiveSpinors)
      (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (HermitianSectionH3ClosedRange.allChartRange (F := C6) (V := (complexCore C).Fiber)
      I g ρ a b ha hb MetricTwoFormRange4.imaginarySelfDual)
    (HermitianSectionH3ClosedRange.isClosed_allChartRange (F := C6)
      (V := (complexCore C).Fiber) I g ρ a b ha hb MetricTwoFormRange4.imaginarySelfDual
      MetricTwoFormRange4.isClosed_imaginarySelfDual)
    (fun s => QuadraticH3Completion4.smoothPolarizationH3 g q hm hq ρ a b ha hb s)
    (QuadraticSmoothRange4.polarized_mem_allChartRange C g q hm hq ρ a b ha hb)
    (fun s => (QuadraticFixedH3Bound4.exists_fixed_smooth_H3_bound (C := C)
      g q hm hq ρ a b ha hb s).imp (fun _ h => h.2))
    (QuadraticCompletedRange4.exists_unique_closedPolarizationH3 (C := C) g q hm hq ρ a b ha hb)

end IndexTheory.Index.Spin4.QuadraticDerivativeCompact4
