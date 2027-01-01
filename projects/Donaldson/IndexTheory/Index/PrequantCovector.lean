import IndexTheory.Index.S00bPrequantumData
import DifferentialGeometry.Tensor.Exterior.Cotangent
import Mathlib.Tactic.Linter

/-!
# Prequantization (S8, part 2): one-forms as covector fields

The conversion of a smooth alternating one-form to a smooth real covector field
(`toCovector`, as in Codex's `SmoothOneFormCovector4`, which is not in this iteration's import
closure), its inverse law `ofCotangent_toCovector`, and the consequence that the chart exterior
derivative of the covector field is the DG exterior derivative of the form
(`chartExteriorDerivative_toCovector`).
-/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Bundle Set Filter FiberBundle DifferentialGeometry
open IndexTheory.Index.Spin4 IndexTheory.Index.Spin4.VariationWeitzenbock4
open scoped Topology Manifold ContDiff Bundle

namespace IndexTheory.Index.PrequantizationProof

attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace

local notation "R4" => EuclideanSpace ℝ (Fin 4)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A smooth alternating one-form as a smooth real covector field. -/
def toCovector (α : DifferentialForm I M 1) : SmoothRealOneForm (I := I) (M := M) where
  toFun x := (ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := TangentSpace I x) (F := ℝ) (0 : Fin 1)).symm (α x)
  contMDiff_toFun := by
    intro x₀
    let ea := trivializationAt (R4 [⋀^Fin 1]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin 1) R4 (TangentSpace I) ℝ
        (Bundle.Trivial M ℝ)) x₀
    let ec := trivializationAt (R4 →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] ℝ) x₀
    rw [Bundle.Trivialization.contMDiffAt_section_iff ec
      (mem_baseSet_trivializationAt _ _ x₀)]
    have ha := (Bundle.Trivialization.contMDiffAt_section_iff ea
      (mem_baseSet_trivializationAt _ _ x₀)).mp (α.contMDiff x₀)
    let L := (ContinuousAlternatingMap.ofSubsingletonLIE
      (𝕜 := ℝ) (E := R4) (F := ℝ) (0 : Fin 1)).symm.toLinearIsometry.toContinuousLinearMap
    have hc := L.contDiff.contMDiff.contMDiffAt.comp x₀ ha
    apply hc.congr_of_eventuallyEq
    filter_upwards [ea.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ x₀),
      ec.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ x₀)] with x hxa hxc
    dsimp only [ea, ec, Function.comp_apply]
    rw [continuousAlternatingMap_trivializationAt_apply]
    ext v
    rw [hom_trivializationAt_apply]
    simp [L, ContinuousLinearMap.inCoordinates]
    rfl

@[simp] theorem toCovector_apply (α : DifferentialForm I M 1) (x : M)
    (v : TangentSpace I x) : toCovector α x v = α x (fun _ => v) := rfl

theorem ofCotangent_toCovector (α : DifferentialForm I M 1) :
    DifferentialForm.ofCotangent (fun x => toCovector α x) (toCovector α).contMDiff = α := by
  ext x v
  rw [DifferentialForm.ofCotangent_apply, toCovector_apply]
  congr 1
  ext i
  exact congrArg v (Subsingleton.elim 0 i)

variable [BoundarylessManifold I M] [I.Boundaryless]

/-- The chart exterior derivative of the covector field of a global one-form is its DG exterior
derivative. -/
theorem chartExteriorDerivative_toCovector (α : DifferentialForm I M 1) (x : M)
    (X Y : TangentSpace I x) :
    S00bPrequantization.chartExteriorDerivative (fun y => toCovector α y) x X Y =
      DifferentialForm.exteriorDerivative α x ![X, Y] := by
  rw [S00bPrequantization.chartExteriorDerivative_eq_realExterior]
  unfold SmoothDPlus4.realExterior
  rw [ofCotangent_toCovector]

end IndexTheory.Index.PrequantizationProof

#lint- only unusedArguments simpNF checkType synTaut
