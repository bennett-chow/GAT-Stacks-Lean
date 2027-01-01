import Continuation.DeterminantCurvature.Chart.LocalCurvature
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-! Selected original chart-curvature slice. See the project notes and provenance.json. -/

namespace IndexTheory.Index

noncomputable section
open DifferentialGeometry.Geometry.Connection Filter
open scoped Topology ContDiff

variable {V E W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The endomorphism-valued local curvature, bundling the upstream pointwise
formula without changing its sign or ordered-pair convention. -/
def connectionFormCurvatureEnd (A : V → V →L[ℝ] E →L[ℝ] E)
    (x X Y : V) : E →L[ℝ] E :=
  fderiv ℝ A x X Y - fderiv ℝ A x Y X +
    (A x X).comp (A x Y) - (A x Y).comp (A x X)

@[simp] theorem connectionFormCurvatureEnd_apply
    (A : V → V →L[ℝ] E →L[ℝ] E) (x X Y : V) (u : E) :
    connectionFormCurvatureEnd A x X Y u = connectionFormCurvature A x X Y u := rfl

/-- The genuine Cartan curvature as a continuous alternating two-form at a
point. No smoothness hypothesis is needed for this algebraic bundling of the
upstream derivative; differentiability is needed in the transformation law. -/
def connectionFormCurvatureTwoForm (A : V → V →L[ℝ] E →L[ℝ] E) (x : V) :
    V [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E) where
  toFun v := connectionFormCurvatureEnd A x (v 0) (v 1)
  map_update_add' v i a b := by
    fin_cases i <;> simp [connectionFormCurvatureEnd, map_add,
      ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
    all_goals abel
  map_update_smul' v i c a := by
    fin_cases i <;> simp [connectionFormCurvatureEnd, map_smul,
      ContinuousLinearMap.smul_comp]
    all_goals module
  map_eq_zero_of_eq' v i j hv hij := by
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · change v 0 = v 1 at hv
      simp [connectionFormCurvatureEnd, hv]
    · change v 1 = v 0 at hv
      simp [connectionFormCurvatureEnd, hv]
    · exact False.elim (hij rfl)
  cont := by
    simp only [connectionFormCurvatureEnd]
    fun_prop

@[simp] theorem connectionFormCurvatureTwoForm_apply
    (A : V → V →L[ℝ] E →L[ℝ] E) (x : V) (v : Fin 2 → V) (u : E) :
    connectionFormCurvatureTwoForm A x v u =
      connectionFormCurvature A x (v 0) (v 1) u := rfl

end
end IndexTheory.Index
