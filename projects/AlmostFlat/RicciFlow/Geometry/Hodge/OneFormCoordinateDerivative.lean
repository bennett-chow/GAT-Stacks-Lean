/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FormCoordinates
import Mathlib.Analysis.Calculus.FDeriv.Bilinear

/-! # The ordinary antisymmetric derivative is the actual exterior derivative -/

noncomputable section
open Bundle Manifold Set ContinuousAlternatingMap
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.DifferentialForm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless]

/-- The actual chart derivative of a smooth one-form has the usual signed
antisymmetrization, evaluated on the actual inverse-chart tangent vectors. -/
theorem fderiv_oneFormInExtChart_sub (α : DifferentialForm I M 1) (p : M)
    {z : E} (hz : z ∈ (extChartAt I p).target) (u v : E) :
    fderiv ℝ (oneFormInExtChart (toCotangent α) p) z u v -
      fderiv ℝ (oneFormInExtChart (toCotangent α) p) z v u =
        exteriorDerivative α ((extChartAt I p).symm z)
          ![mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm z u,
            mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm z v] := by
  let omega := oneFormInExtChart (toCotangent α) p
  let rep := formInExtChart α p
  have hd : DifferentiableAt ℝ omega z :=
    ((contDiffOn_oneFormInExtChart α p).contDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hz)).differentiableAt (by simp)
  have hr : DifferentiableAt ℝ rep z :=
    ((contDiffOn_formInExtChart α p).contDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hz)).differentiableAt (by simp)
  have h := extDeriv_apply hr ![u, v]
  have h0 : (Fin.removeNth (n := 1) 0 ![u, v]) = fun _ : Fin 1 => v := by
    ext i
    fin_cases i
    rfl
  have h1 : (Fin.removeNth (n := 1) 1 ![u, v]) = fun _ : Fin 1 => u := by
    ext i
    fin_cases i
    rfl
  have heval (a b : E) : fderiv ℝ (fun y => rep y (fun _ : Fin 1 => a)) z b =
      fderiv ℝ omega z b a := by
    change fderiv ℝ (fun y => omega y a) z b = _
    rw [fderiv_clm_apply hd (differentiableAt_const a)]
    simp
  rw [Fin.sum_univ_two, h0, h1] at h
  norm_num at h
  rw [heval v u, heval u v] at h
  change extDeriv (formInExtChart α p) z ![u, v] = _ at h
  rw [extDeriv_formInExtChart α p hz] at h
  refine h.symm.trans ?_
  change (exteriorDerivative α ((extChartAt I p).symm z))
    (fun i => mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm z (![u, v] i)) = _
  congr 1
  ext i
  fin_cases i <;> rfl

end DifferentialGeometry.DifferentialForm
