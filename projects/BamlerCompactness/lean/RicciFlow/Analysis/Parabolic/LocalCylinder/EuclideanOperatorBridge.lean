/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.LocalCylinder.MaximumPrinciple
import DifferentialGeometry.Analysis.Parabolic.Euclidean.Nondivergence.LowerOrder

/-! # The closed-time cylinder operator and canonical Euclidean coefficients -/
set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff
namespace RicciFlow.Analysis.Parabolic.LocalCylinder
open DifferentialGeometry.Analysis.Schauder
open DifferentialGeometry.Analysis.Parabolic.Euclidean
variable {ι : Type*} [Fintype ι]

/-- The actual cylinder operator agrees with the canonical Euclidean diffusion
and drift contractions, retaining the time derivative within the original slab. -/
theorem cylinderOperator_eq_time_sub_euclidean_terms
    (a b : ℝ) (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (B : ℝ → EuclideanSpace ℝ ι → ι → ℝ)
    (u : ℝ → EuclideanSpace ℝ ι → ℝ) (p : ParabolicPoint (EuclideanSpace ℝ ι)) :
    cylinderOperator a b (EuclideanSpace.basisFun ι ℝ) A
      (fun t x => ∑ i, B t x i • EuclideanSpace.basisFun ι ℝ i) u p.time p.space =
    derivWithin (fun t => u t p.space) (Icc a b) p.time -
      parabolicVariableMatrixLap (fun i j q => A q.time q.space i j) u p -
      parabolicDriftTerm (fun i q => B q.time q.space i) u p := by
  classical
  simp only [cylinderOperator, parabolicVariableMatrixLap, matrixLap, parabolicSpatialJet,
    hessianCurryEquiv_iteratedFDeriv_two_eq_fderiv,
    parabolicDriftTerm, parabolicGradientComponent, map_sum, map_smul, smul_eq_mul]
  congr 2
  funext i
  congr 1
  simp [continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]

end RicciFlow.Analysis.Parabolic.LocalCylinder
