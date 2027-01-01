import IndexTheory.Index.SpinCIntrinsicCurvatureAction4
import IndexTheory.Index.SmoothRealCovectorSharp4
import IndexTheory.Index.MetricComplexTwoFormCore4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ComplexTwoFormContraction4
open Bundle DifferentialGeometry Set Filter
open Spin4 Spin4.IntrinsicCurvatureAction4 Spin4.VariationWeitzenbock4
open MetricComplexTwoForm4
open scoped Manifold ContDiff Topology
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Real covector v ↦ Im beta(v,X), written with the pinned continuous curry. -/
def imaginaryContraction (β : V [⋀^Fin 2]→L[ℝ] ℂ) (X : V) : V →L[ℝ] ℝ :=
  -(Complex.imCLM.comp (β.toContinuousMultilinearMap.curryRight ![X]))

theorem imaginaryContraction_apply (β : V [⋀^Fin 2]→L[ℝ] ℂ) (X v : V) :
    imaginaryContraction β X v = -(β ![X,v]).im := by
  change -(β (Fin.snoc ![X] v)).im = _
  have he : Fin.snoc ![X] v = ![X,v] := by
    ext i
    fin_cases i <;> rfl
  rw [he]

local notation "R4" => EuclideanSpace ℝ (Fin 4)
attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Contraction of an actual smooth complex tangent two-form with an actual
smooth tangent section gives the original smooth real covector carrier. -/
def contractionSection (β : SmoothComplexTwoForm (I := I) (M := M))
    (X : ContMDiffSection I R4 ∞ (TangentSpace I : M → Type _)) :
    SmoothRealOneForm (I := I) (M := M) where
  toFun x := imaginaryContraction (β x) (X x)
  contMDiff_toFun := by
    intro x
    rw [contMDiffAt_hom_bundle]
    refine ⟨contMDiffAt_id,?_⟩
    apply contMDiffAt_clm_of_pointwise
    intro v
    let e := trivializationAt R4 (TangentSpace I) x
    have hv : ContMDiffAt I I.tangent ∞
        (fun y => (⟨y,e.symmL ℝ y v⟩ : TangentBundle I M)) x :=
      (e.contMDiffOn_symmL_section v).contMDiffAt
      (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt R4 (TangentSpace I) x))
    have hb := contMDiffAt_tangentTwoForm_apply (fun y => β y) (fun y => X y)
      (fun y => e.symmL ℝ y v) x (β.contMDiff x) (X.contMDiff x) hv
    have hh := ((Complex.imCLM.contDiff (n := ∞)).contMDiff.contMDiffAt.comp x hb).neg
    apply hh.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun y => by
      change (Bundle.Trivial.trivialization M ℝ).continuousLinearMapAt ℝ y
          (imaginaryContraction (β y) (X y) (e.symmL ℝ y v)) =
        -(β y ![X y,e.symmL ℝ y v]).im
      rw [Bundle.Trivial.continuousLinearMapAt_trivialization]
      exact imaginaryContraction_apply (β y) (X y) (e.symmL ℝ y v)

theorem contractionSection_apply (β : SmoothComplexTwoForm (I := I) (M := M))
    (X : ContMDiffSection I R4 ∞ (TangentSpace I : M → Type _))
    (x : M) (v : TangentSpace I x) :
    contractionSection β X x v = -(β x ![X x,v]).im :=
  imaginaryContraction_apply (β x) (X x) v
end IndexTheory.Index.ComplexTwoFormContraction4
#print axioms IndexTheory.Index.ComplexTwoFormContraction4.contractionSection
#lint- only unusedArguments simpNF synTaut
