import IndexTheory.Index.SpinorQuadraticCompletedRange4
import IndexTheory.Index.SpinorQuadraticAmbientStructure4
import IndexTheory.Index.SpinorQuadraticAmbientSelection4
import IndexTheory.Index.SpinorQuadraticSmoothSection4
import Mathlib.Tactic.Linter
/- Source-bound compatibility retarget of four previously FULL circle leaves.
Only their imports are consolidated onto the current canonical selected maps.
All actual mathematical proof bodies and exported namespaces are retained. -/
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
namespace IndexTheory.Index.Spin4.QuadraticCircle4
open Bundle Set Filter DifferentialGeometry
open MetricComplexTwoForm4 QuadraticPolarization4 QuadraticDescent4
open HermitianSectionChartL2 DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff Topology
local notation "E4" => EuclideanSpace ℝ (Fin 4)
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))

open QuadraticSmoothSection4

/-- The original smooth quadratic in the genuine metric C6 core is invariant
under a constant circle scalar on the original positive-spinor bundle. -/
theorem quadratic_circle (z : Circle)
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber) :
    quadratic C g q hm hq ((z : ℂ) • s) = quadratic C g q hm hq s := by
  apply ContMDiffSection.ext
  intro x
  change fiberEquiv C g q x (bundleQuadratic C g q x ((z : ℂ) • s x)) =
    fiberEquiv C g q x (bundleQuadratic C g q x (s x))
  exact congrArg (fiberEquiv C g q x) (bundleQuadratic_circle C g q x z (s x))

/-- The same simultaneous circle action preserves the actual normalized
smooth polarization in the original metric two-form bundle. -/
theorem polarized_circle (z : Circle)
    (s t : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber) :
    polarized C g q hm hq ((z : ℂ) • s) ((z : ℂ) • t) =
      polarized C g q hm hq s t := by
  unfold polarized
  rw [← smul_add,quadratic_circle,quadratic_circle,quadratic_circle]

end IndexTheory.Index.Spin4.QuadraticCircle4

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.Spin4.QuadraticAmbientCircle4
private theorem circle_from_dense {S X Z : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Z]
    (e : S → X) (he : DenseRange e)
    (a : X → X) (ha : Continuous a) (b : S → S)
    (hab : ∀ s, a (e s) = e (b s))
    (F : X → X → Z) (hF : ∀ x, Continuous (F x))
    (hs : ∀ x y, F x y = F y x)
    (f : S → S → Z) (hFe : ∀ s t, F (e s) (e t) = f s t)
    (hf : ∀ s t, f (b s) (b t) = f s t) :
    ∀ x y, F (a x) (a y) = F x y := by
  have hleft : ∀ s y, F (a (e s)) (a y) = F (e s) y := by
    intro s
    apply isClosed_property (p := fun y => F (a (e s)) (a y) = F (e s) y) he
      (isClosed_eq ((hF (a (e s))).comp ha) (hF (e s)))
    intro t
    rw [hab,hab,hFe,hFe]
    exact hf s t
  intro x y
  have hright : F (a y) (a x) = F y x :=
    isClosed_property (p := fun t => F (a y) (a t) = F y t) he
      (isClosed_eq ((hF (a y)).comp ha) (hF y))
      (fun s => (hs (a y) (a (e s))).trans ((hleft s y).trans (hs (e s) y))) x
  exact (hs (a x) (a y)).trans (hright.trans (hs y x))

private theorem constant_smul_continuous {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (z : ℂ) : Continuous (fun x : X => z • x) :=
  continuous_const.smul continuous_id
open QuadraticH3Completion4
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Sobolev.Chart DifferentialGeometry.Integral.Measure
open MetricComplexTwoForm4 QuadraticPolarization4 QuadraticSmoothSection4
open HermitianSectionChartL2 HermitianSectionL2 WeakDirac4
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


open QuadraticAmbientSelection4

/-- Constant-circle invariance of the SAME actual completed original H4 polarization,
into original metric C6 H3. This is a simultaneous action in both real slots. -/
abbrev polarization_circle (z : Circle) :=
  @circle_from_dense (PositiveSmoothL2 C g) _ _
    (QuadraticAmbientStructure4.inputNormedAddCommGroup g ρ a b ha hb)
    (QuadraticAmbientStructure4.outputNormedAddCommGroup g ρ a b ha hb)
    (HermitianSectionH4.smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (HermitianSectionH4.denseRange_smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (fun x => (z : ℂ) • x)
    (@constant_smul_continuous _
      (QuadraticAmbientStructure4.inputNormedAddCommGroup g ρ a b ha hb)
      ((quadraticOriginalDict% inputComplexNormedSpace) g ρ a b ha hb) (z : ℂ))
    (fun s => (z : ℂ) • s)
    (fun s => (map_smul (HermitianSectionH4.smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) (z : ℂ) s).symm)
    (fun x y => polarizationH3 (C := C) g q hm hq ρ a b ha hb x y)
    (QuadraticAmbientStructure4.polarizationH3_continuous_right (C := C) g q hm hq ρ a b ha hb)
    (polarizationH3_spec (C := C) g q hm hq ρ a b ha hb).2.2
    (fun s t => smoothPolarizationH3 g q hm hq ρ a b ha hb s t)
    (polarizationH3_spec (C := C) g q hm hq ρ a b ha hb).1
    (fun s t => congrArg (HermitianSectionH3.smoothEmbeddingH3 (F := C6) (V := (complexCore C).Fiber) I g ρ a b ha hb)
      (QuadraticCircle4.polarized_circle C g q hm hq z s t))

/-- The original completed quadratic diagonal is invariant under a constant circle. -/
abbrev quadratic_circle (z : Circle)
    (u : HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) :=
  polarization_circle (C := C) g q hm hq ρ a b ha hb z u u

end IndexTheory.Index.Spin4.QuadraticAmbientCircle4

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.Spin4.QuadraticAmbientInclusion4
private theorem equal_of_dense_symmetric {S X Z : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Z]
    (e : S → X) (he : DenseRange e) (F G : X → X → Z)
    (hF : ∀ x, Continuous (F x)) (hG : ∀ x, Continuous (G x))
    (hFs : ∀ x y, F x y = F y x) (hGs : ∀ x y, G x y = G y x)
    (hs : ∀ s t, F (e s) (e t) = G (e s) (e t)) :
    ∀ x y, F x y = G x y := by
  have hleft (s : S) (y : X) : F (e s) y = G (e s) y :=
    congrFun (he.equalizer (hF (e s)) (hG (e s)) (funext (hs s))) y
  intro x y
  have hright : F y = G y := he.equalizer (hF y) (hG y) (funext (fun s =>
    (hFs y (e s)).trans ((hleft s y).trans (hGs (e s) y))))
  exact (hFs x y).trans ((congrFun hright x).trans (hGs y x))

private theorem paired_agreement {S Z : Type*} {F G b : S → S → Z}
    (hF : ∀ s t, F s t = b s t) (hG : ∀ s t, G s t = b s t) :
    ∀ s t, F s t = G s t := fun s t => (hF s t).trans (hG s t).symm

private theorem map_symmetry {X Y Z : Type*} {B : X → X → Y}
    (h : ∀ x y, B x y = B y x) (f : Y → Z) :
    ∀ x y, f (B x y) = f (B y x) := fun x y => congrArg f (h x y)

open QuadraticH3Completion4
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Sobolev.Chart DifferentialGeometry.Integral.Measure
open MetricComplexTwoForm4 QuadraticPolarization4 QuadraticSmoothSection4
open HermitianSectionChartL2 HermitianSectionL2 WeakDirac4
open HermitianSectionH3ClosedRange MetricTwoFormRange4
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

private abbrev closed_continuous_right
    (u : HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) :=
  ((QuadraticCompletedRange4.exists_unique_closedPolarizationH3 (C := C) g q hm hq ρ a b ha hb).choose_spec.2.choose u).continuous.subtype_val

private abbrev ambient_continuous_right
    (u : HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) :=
  ((QuadraticH3Completion4.exists_unique_polarizationH3 (C := C) g q hm hq ρ a b ha hb).choose_spec.2.choose u).continuous

private abbrev closed_symmetry_val :=
  map_symmetry (QuadraticCompletedRange4.polarizationH3Closed_spec (C := C) g q hm hq ρ a b ha hb).2.2 Subtype.val

private abbrev smooth_agreement_val :=
  paired_agreement
    (QuadraticCompletedRange4.polarizationH3Closed_spec (C := C) g q hm hq ρ a b ha hb).1
    (QuadraticAmbientSelection4.polarizationH3_spec (C := C) g q hm hq ρ a b ha hb).1

/-- The selected closed-range completion includes into exactly the SAME
selected original ambient bilinear map, for arbitrary original H4 inputs. -/
abbrev polarization_val_eq :=
  @equal_of_dense_symmetric (PositiveSmoothL2 C g) _ _
    (QuadraticAmbientStructure4.inputNormedAddCommGroup g ρ a b ha hb)
    (QuadraticAmbientStructure4.outputNormedAddCommGroup g ρ a b ha hb)
    (HermitianSectionH4.smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (HermitianSectionH4.denseRange_smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (fun x y => ((QuadraticCompletedRange4.exists_unique_closedPolarizationH3 (C := C) g q hm hq ρ a b ha hb).choose_spec.2.choose x y).val)
    (fun x y => (QuadraticH3Completion4.exists_unique_polarizationH3 (C := C) g q hm hq ρ a b ha hb).choose_spec.2.choose x y)
    (closed_continuous_right g q hm hq ρ a b ha hb)
    (ambient_continuous_right g q hm hq ρ a b ha hb)
    (closed_symmetry_val g q hm hq ρ a b ha hb)
    (QuadraticAmbientSelection4.polarizationH3_spec g q hm hq ρ a b ha hb).2.2
    (smooth_agreement_val g q hm hq ρ a b ha hb)

/-- The actual completed quadratics agree under the inherited ambient inclusion. -/
abbrev quadratic_val_eq
    (u : HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) :=
  polarization_val_eq g q hm hq ρ a b ha hb u u
end IndexTheory.Index.Spin4.QuadraticAmbientInclusion4

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.Spin4.QuadraticClosedCircle4
private theorem lift_circle {X Z : Type*} {P : Z → Prop}
    {F : X → X → Subtype P} {G : X → X → Z} {a : X → X}
    (hG : ∀ x y, G (a x) (a y) = G x y)
    (hFG : ∀ x y, (F x y).val = G x y) :
    ∀ x y, F (a x) (a y) = F x y := by
  intro x y
  exact Subtype.ext ((hFG _ _).trans ((hG x y).trans (hFG x y).symm))
open QuadraticH3Completion4
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Sobolev.Chart DifferentialGeometry.Integral.Measure
open MetricComplexTwoForm4 QuadraticPolarization4 QuadraticSmoothSection4
open HermitianSectionChartL2 HermitianSectionL2 WeakDirac4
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

/-- Simultaneous constant-Circle invariance of the SAME selected completed
polarization in its original inherited all-chart closed H3 target. -/
abbrev polarization_circle (z : Circle) :=
  lift_circle
    (QuadraticAmbientCircle4.polarization_circle (C := C) g q hm hq ρ a b ha hb z)
    (QuadraticAmbientInclusion4.polarization_val_eq (C := C) g q hm hq ρ a b ha hb)

/-- The diagonal of that exact selected closed-target quadratic is invariant. -/
abbrev quadratic_circle (z : Circle)
    (u : HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) :=
  polarization_circle (C := C) g q hm hq ρ a b ha hb z u u
end IndexTheory.Index.Spin4.QuadraticClosedCircle4

