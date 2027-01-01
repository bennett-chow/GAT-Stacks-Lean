import Continuation.SpinCCompatibility.Donor.DeterminantConnection4
import Continuation.DeterminantCurvature.Reference.CircleCalculus

/-! # The original supplied determinant operator's overlap law -/

namespace IndexTheory.Index.Spin4.SpinCConnectionForms4
noncomputable section
open Bundle Set Filter
open scoped Manifold ContDiff Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {C : SpinCCocycle4 I M ι} (A : SpinCConnectionForms4 C)

set_option backward.isDefEq.respectTransparency false in
/-- The actual determinant-line coefficient law follows from the character's
differentiated overlap law. -/
theorem determinantOperatorForm_overlap (i j : ι) (x : M)
    (hx : x ∈ C.baseSet i ∩ C.baseSet j) (X : TangentSpace I x) :
    mvfderiv I (C.determinantRealCore.coordChange i j) x X +
      (A.determinantOperatorForm j x X).comp (C.determinantRealCore.coordChange i j x) =
      (C.determinantRealCore.coordChange i j x).comp (A.determinantOperatorForm i x X) := by
  have hδ := ((C.contMDiffOn_determinant i j).contMDiffAt
    (((C.isOpen_baseSet i).inter (C.isOpen_baseSet j)).mem_nhds hx)).mdifferentiableAt (by simp)
  have htr : C.determinantRealCore.coordChange i j = fun y =>
      ContinuousLinearMap.lsmul ℝ ℂ (spinCDeterminant (C.transition i j y) : ℂ) := by
    funext y
    rfl
  rw [htr, DeterminantConnection4.Helpers.mvfderiv_clm_comp_apply _ hδ X]
  apply ContinuousLinearMap.ext
  intro z
  change mvfderiv I (fun y => (spinCDeterminant (C.transition i j y) : ℂ)) x X * z +
    A.determinantForm j x X * ((spinCDeterminant (C.transition i j x) : ℂ) * z) =
    (spinCDeterminant (C.transition i j x) : ℂ) * (A.determinantForm i x X * z)
  rw [A.determinant_overlap i j x hx X]
  have hn : (spinCDeterminant (C.transition i j x) : ℂ) ≠ 0 := Circle.coe_ne_zero _
  field_simp
  ring

end
end IndexTheory.Index.Spin4.SpinCConnectionForms4
