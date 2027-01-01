/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ParametricIntegral
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscDensityFrame

/-! # Analytic determinant of the undivided minor -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- Holomorphy of the determinant of a varying endomorphism.
No nonvanishing condition is imposed. -/
def nativeDiscAnalyticDetContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (W : E → E →L[ℂ] E) (x : E), AnalyticAt ℂ W x →
    AnalyticAt ℂ (fun y => (W y).det) x

/-- Apply the finite permutation expansion to the analytic
entries of the endomorphism in any fixed complex basis. -/
theorem native_disc_analytic_det : nativeDiscAnalyticDetContract := by
  intro E _ _ _ W x hw
  let e := Module.finBasis ℂ E
  let J := (Module.End.toContinuousLinearMap (𝕜 := ℂ) E).symm.trans
    (LinearMap.toMatrixAlgEquiv e)
  have hdet (w : E) : (W w).det = (J (W w)).det :=
    (LinearMap.det_toMatrix e (W w).toLinearMap).symm
  have ha (i j : Fin (Module.finrank ℂ E)) :
      AnalyticAt ℂ (fun w => J (W w) i j) x := by
    let l : (E →L[ℂ] E) →ₗ[ℂ] ℂ :=
      { toFun := fun T => J T i j
        map_add' := by intros; rw [map_add]; rfl
        map_smul' := by intros; rw [map_smul]; rfl }
    exact (l.toContinuousLinearMap.analyticAt _).comp hw
  simp_rw [hdet, Matrix.det_apply']
  refine Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul ?_
  exact Finset.analyticAt_fun_prod _ fun i _ => ha (σ i) i

end DifferentialGeometry.PDE.RicciFlow
end
