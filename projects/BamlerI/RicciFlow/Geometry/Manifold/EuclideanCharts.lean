/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.ParabolicChartSmoothness
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-! # Genuine Euclidean charts without changing the original manifold model -/
set_option autoImplicit false
noncomputable section
open Set Manifold TopologicalSpace
open scoped ContDiff
namespace RicciFlow.Geometry.Manifold
open DifferentialGeometry.Analysis.Schauder
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]

/-- The genuine extended chart, followed by the fixed Euclidean linear
identification. Its inverse is the actual one used by the parabolic coefficients. -/
def euclideanChart (I : ModelWithCorners ℝ E H) [I.Boundaryless] (p : M) :
    OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
  ({ toPartialEquiv := extChartAt I p
     open_source := isOpen_extChartAt_source p
     open_target := isOpen_extChartAt_target p
     continuousOn_toFun := continuousOn_extChartAt p
     continuousOn_invFun := continuousOn_extChartAt_symm p } :
    OpenPartialHomeomorph M E).transHomeomorph
    (toEuclidean (E := E)).toHomeomorph

@[simp] theorem euclideanChart_apply (p x : M) :
    euclideanChart I p x = toEuclidean (extChartAt I p x) := rfl

@[simp] theorem euclideanChart_symm_apply (p : M)
    (x : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    (euclideanChart I p).symm x =
      (extChartAt I p).symm ((toEuclidean (E := E)).symm x) := rfl

@[simp] theorem euclideanChart_source (p : M) :
    (euclideanChart I p).source = (extChartAt I p).source := rfl

@[simp] theorem euclideanChart_target (p : M) :
    (euclideanChart I p).target =
      (toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target := rfl

variable [IsManifold I ∞ M]

/-- The Euclidean chart map is smooth in the original manifold model. -/
theorem euclideanChart_contMDiffOn (p : M) :
    ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞
      (euclideanChart I p) (euclideanChart I p).source := by
  have hh := (toEuclidean (E := E)).contDiff.contMDiff.comp_contMDiffOn
    (contMDiffOn_extChartAt (I := I) (x := p) (n := ∞))
  change ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞
    (fun x => toEuclidean (extChartAt I p x)) (extChartAt I p).source
  simpa only [Function.comp_def, extChartAt_source] using hh

/-- The actual Euclidean inverse is smooth into the original manifold model. -/
theorem euclideanChart_symm_contMDiffOn (p : M) :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) I ∞
      (euclideanChart I p).symm (euclideanChart I p).target :=
  (contMDiffOn_extChartAt_symm p).comp
    (toEuclidean (E := E)).symm.contDiff.contMDiff.contMDiffOn (fun _ hx => hx)

end RicciFlow.Geometry.Manifold
