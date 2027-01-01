import IndexTheory.Index.MetricCotangentH4Real
import Mathlib.Tactic.Linter
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency true
open Bundle Set Filter MeasureTheory
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace IndexTheory.Index.MetricCotangentConjugationScalar
open MetricComplexCotangent MetricCotangentL2Real MetricCotangentH1Real MetricCotangentH3Real
open HermitianSectionChartL2 HermitianSectionH4 MetricCotangentH4Real
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {g : SmoothRiemannianMetric I M} (Q : MetricCoframeCover g ι)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ R4))
variable [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet)


set_option backward.isDefEq.respectTransparency true


private local instance lowerH3NormedAddCommGroup : NormedAddCommGroup
    (MetricCotangentH3Real.ComplexH3 Q ρ a b ha hb) := inferInstance

private local instance lowerH3ComplexInnerProductSpace : InnerProductSpace ℂ
    (MetricCotangentH3Real.ComplexH3 Q ρ a b ha hb) :=
  HermitianSectionH3.h3InnerProductSpace (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb

private local instance lowerH3ComplexNormedSpace : NormedSpace ℂ
    (MetricCotangentH3Real.ComplexH3 Q ρ a b ha hb) := inferInstance

private local instance lowerH3RealNormedSpace : NormedSpace ℝ
    (MetricCotangentH3Real.ComplexH3 Q ρ a b ha hb) :=
  NormedSpace.restrictScalars ℝ ℂ (MetricCotangentH3Real.ComplexH3 Q ρ a b ha hb)

private local instance complexH4NormedAddCommGroup : NormedAddCommGroup
    (ComplexH4 Q ρ a b ha hb) :=
  Submodule.normedAddCommGroup (h4Submodule (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
private local instance complexH4SeminormedAddCommGroup : SeminormedAddCommGroup
    (ComplexH4 Q ρ a b ha hb) :=
  (complexH4NormedAddCommGroup Q ρ a b ha hb).toSeminormedAddCommGroup
private local instance complexH4MetricSpace : MetricSpace
    (ComplexH4 Q ρ a b ha hb) :=
  (complexH4NormedAddCommGroup Q ρ a b ha hb).toMetricSpace


private local instance complexH4ComplexInnerProductSpace : InnerProductSpace ℂ
    (ComplexH4 Q ρ a b ha hb) :=
  HermitianSectionH4.h4InnerProductSpace (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb

private local instance complexH4ComplexNormedSpace : NormedSpace ℂ
    (ComplexH4 Q ρ a b ha hb) :=
  (complexH4ComplexInnerProductSpace Q ρ a b ha hb).toNormedSpace


set_option synthInstance.maxHeartbeats 1000000 in
private local instance complexH4T2Space : T2Space (ComplexH4 Q ρ a b ha hb) :=
  T2Space.of_injective_continuous
    (HermitianSectionH4.toH3_injective (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
    (HermitianSectionH4.toH3 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb).continuous


set_option synthInstance.maxHeartbeats 1000000 in
private local instance complexH4RealModule : Module ℝ (ComplexH4 Q ρ a b ha hb) :=
  Submodule.module' (h4Submodule (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)


private local instance complexH4RealNormedSpace : NormedSpace ℝ (ComplexH4 Q ρ a b ha hb) :=
  NormedSpace.restrictScalars ℝ ℂ (ComplexH4 Q ρ a b ha hb)


private local instance complexH4ScalarTower : IsScalarTower ℝ ℂ (ComplexH4 Q ρ a b ha hb) where
  smul_assoc c d u := Subtype.ext (smul_assoc c d u.1)

set_option backward.isDefEq.respectTransparency false

private theorem conjugation_smul_of_faithful {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
    (JX : X →ₗᵢ[ℝ] X) (JY : Y →ₗᵢ[ℝ] Y)
    (f : X →L[ℂ] Y) (hf : Function.Injective f)
    (hcomm : ∀ x, f (JX x) = JY (f x))
    (hscalar : ∀ (c : ℂ) (x : Y), JY (c • x) = star c • JY x)
    (c : ℂ) (x : X) : JX (c • x) = star c • JX x := by
  apply hf
  rw [hcomm, map_smul, hscalar, map_smul, hcomm]

/-- Complex antilinearity on the SAME literal H1 follows from its faithful
original L2 inclusion and the actual L2 conjugation law. -/
theorem conjugationH1_complex_smul (c : ℂ)
    (u : MetricCotangentH1Real.ComplexH1 Q ρ a b ha hb) :
    MetricCotangentH1Real.conjugationH1 Q ρ a b ha hb (c • u) =
      star c • MetricCotangentH1Real.conjugationH1 Q ρ a b ha hb u := by
  exact conjugation_smul_of_faithful
    (MetricCotangentH1Real.conjugationH1 Q ρ a b ha hb) (conjugation Q)
    (HermitianSectionH1.inclusion (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
    (HermitianSectionH1.inclusion_injective (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
    (MetricCotangentH1Real.inclusion_conjugationH1 Q ρ a b ha hb)
    (conjugation_complex_smul Q) c u

/-- Complex antilinearity on the SAME literal H2 follows from its faithful
original L2 inclusion and the actual L2 conjugation law. -/
theorem conjugationH2_complex_smul (c : ℂ)
    (u : MetricCotangentH2Real.ComplexH2 Q ρ a b ha hb) :
    MetricCotangentH2Real.conjugationH2 Q ρ a b ha hb (c • u) =
      star c • MetricCotangentH2Real.conjugationH2 Q ρ a b ha hb u := by
  exact conjugation_smul_of_faithful
    (MetricCotangentH2Real.conjugationH2 Q ρ a b ha hb) (conjugation Q)
    (HermitianSectionH2.inclusion (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
    (HermitianSectionH2.inclusion_injective (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
    (MetricCotangentH2Real.inclusion_conjugationH2 Q ρ a b ha hb)
    (conjugation_complex_smul Q) c u

/-- Complex antilinearity on the SAME literal H3 follows from its faithful
original L2 inclusion and the actual L2 conjugation law. -/
theorem conjugationH3_complex_smul (c : ℂ)
    (u : MetricCotangentH3Real.ComplexH3 Q ρ a b ha hb) :
    MetricCotangentH3Real.conjugationH3 Q ρ a b ha hb (c • u) =
      star c • MetricCotangentH3Real.conjugationH3 Q ρ a b ha hb u := by
  exact conjugation_smul_of_faithful
    (MetricCotangentH3Real.conjugationH3 Q ρ a b ha hb) (conjugation Q)
    (HermitianSectionH3.inclusion (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
    (HermitianSectionH3.inclusion_injective (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
    (MetricCotangentH3Real.inclusion_conjugationH3 Q ρ a b ha hb)
    (conjugation_complex_smul Q) c u

/-- Complex antilinearity on the SAME literal H4 follows from its faithful
original L2 inclusion and the actual L2 conjugation law. -/
theorem conjugationH4_complex_smul (c : ℂ)
    (u : MetricCotangentH4Real.ComplexH4 Q ρ a b ha hb) :
    MetricCotangentH4Real.conjugationH4 Q ρ a b ha hb (c • u) =
      star c • MetricCotangentH4Real.conjugationH4 Q ρ a b ha hb u := by
  exact conjugation_smul_of_faithful
    (MetricCotangentH4Real.conjugationH4 Q ρ a b ha hb) (conjugation Q)
    (HermitianSectionH4.inclusion (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
    (HermitianSectionH4.inclusion_injective (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
    (MetricCotangentH4Real.inclusion_conjugationH4 Q ρ a b ha hb)
    (conjugation_complex_smul Q) c u

end IndexTheory.Index.MetricCotangentConjugationScalar
#lint- only unusedArguments simpNF synTaut
