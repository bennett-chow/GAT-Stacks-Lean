import IndexTheory.Index.SmoothDPlus4
import Mathlib.Tactic.Linter

/-! Exact conversion of smooth alternating one-forms to the original smooth
real covector carrier. Both compositions preserve the actual tangent values;
this is not a new Sobolev carrier or a regularity assumption. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.SmoothOneFormCovector4
open Bundle Set Filter FiberBundle DifferentialGeometry
open DifferentialGeometry.DifferentialForm Spin4 Spin4.VariationWeitzenbock4
open scoped Topology Manifold ContDiff Bundle
attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual inverse of the pinned singleton alternating-form conversion. -/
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
    ofCotangent (fun x => toCovector α x) (toCovector α).contMDiff = α := by
  ext x v
  rw [ofCotangent_apply,toCovector_apply]
  congr 1
  ext i
  exact congrArg v (Subsingleton.elim 0 i)

theorem toCovector_ofCotangent (α : SmoothRealOneForm (I := I) (M := M)) :
    toCovector (ofCotangent (fun x => α x) α.contMDiff) = α := by
  ext x v
  rfl

theorem toCovector_add (α β : DifferentialForm I M 1) :
    toCovector (α + β) = toCovector α + toCovector β := by
  ext x v
  rfl

theorem toCovector_smul (r : ℝ) (α : DifferentialForm I M 1) :
    toCovector (r • α) = r • toCovector α := by
  ext x v
  rfl

/-- Exact real-linear equivalence of the two original smooth representations. -/
def linearEquiv : DifferentialForm I M 1 ≃ₗ[ℝ] SmoothRealOneForm (I := I) (M := M) where
  toFun := toCovector
  invFun α := ofCotangent (fun x => α x) α.contMDiff
  left_inv := ofCotangent_toCovector
  right_inv := toCovector_ofCotangent
  map_add' := toCovector_add
  map_smul' := toCovector_smul

theorem realExterior_toCovector [BoundarylessManifold I M] (α : DifferentialForm I M 1) :
    SmoothDPlus4.realExterior (toCovector α) = exteriorDerivative α := by
  unfold SmoothDPlus4.realExterior
  rw [ofCotangent_toCovector]

end IndexTheory.Index.SmoothOneFormCovector4
#lint- only unusedArguments simpNF checkType synTaut
