/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.CenteredLimitBootstrap
import DifferentialGeometry.Geometry.Operator.Hessian.Basic

/-! # The coordinate first-order system behind centered scalar compactness -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Operator
open scoped BigOperators ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A matrix is evaluated in the fixed model basis as a genuine continuous linear map. -/
def centeredCoordinateMatrix
    (B : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ) :
    E →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
  ∑ i, ((chartModelBasis E).coord i).toContinuousLinearMap.smulRight (fun j => B i j)

@[simp] theorem centeredCoordinateMatrix_apply
    (B : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ)
    (v : E) (j : Fin (Module.finrank ℝ E)) :
    centeredCoordinateMatrix B v j = ∑ i, (chartModelBasis E).repr v i * B i j := by
  simp [centeredCoordinateMatrix, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, Pi.smul_apply, smul_eq_mul]

/-- Fixed bilinear contraction of Christoffel arrays with a covector. -/
def centeredCoordinateConnectionAction :
    (Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
      Fin (Module.finrank ℝ E) → ℝ) →L[ℝ]
    (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ]
      E →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => LinearMap.toContinuousLinearMap {
      toFun := fun d => centeredCoordinateMatrix (fun i j => ∑ k, A i j k * d k)
      map_add' := by
        intro d e
        ext v j
        simp [centeredCoordinateMatrix_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c d
        ext v j
        simp [centeredCoordinateMatrix_apply, Finset.mul_sum, mul_left_comm] }
    map_add' := by
      intro A B
      ext d v j
      simp [centeredCoordinateMatrix_apply, add_mul, mul_add, Finset.sum_add_distrib]
    map_smul' := by
      intro c A
      ext d v j
      simp [centeredCoordinateMatrix_apply, Finset.mul_sum, mul_left_comm, mul_assoc] }

@[simp] theorem centeredCoordinateConnectionAction_apply
    (A : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
      Fin (Module.finrank ℝ E) → ℝ)
    (d : Fin (Module.finrank ℝ E) → ℝ) (v : E) (j : Fin (Module.finrank ℝ E)) :
    centeredCoordinateConnectionAction A d v j =
      ∑ i, (chartModelBasis E).repr v i * ∑ k, A i j k * d k := by
  change centeredCoordinateMatrix (fun i j => ∑ k, A i j k * d k) v j = _
  exact centeredCoordinateMatrix_apply _ _ _

/-- The actual coordinate differential is a vector, with one component per model basis vector. -/
def centeredCoordinateDifferential (u : E → ℝ) (z : E) :
    Fin (Module.finrank ℝ E) → ℝ := fun i => partialDeriv i u z

/-- Exact first-order system for the actual coordinate differential.
The forcing is the coordinate Hessian after subtracting the Christoffel term. -/
theorem centeredCoordinateDifferential_system
    (u : E → ℝ) {z : E} (hu : ContDiffAt ℝ ∞ u z)
    (Γ : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
      Fin (Module.finrank ℝ E) → ℝ) :
    fderiv ℝ (centeredCoordinateDifferential u) z =
      centeredCoordinateConnectionAction Γ (centeredCoordinateDifferential u z) +
        centeredCoordinateMatrix (fun i j =>
          partialDeriv i (partialDeriv j u) z - ∑ k, Γ i j k * partialDeriv k u z) := by
  have hd (j : Fin (Module.finrank ℝ E)) :
      DifferentiableAt ℝ (partialDeriv j u) z := by
    exact ((hu.fderiv_right (by simp : ∞ + 1 ≤ ∞)).clm_apply
      contDiffAt_const).differentiableAt (by simp)
  apply ContinuousLinearMap.coe_injective
  apply (chartModelBasis E).ext
  intro i
  ext j
  change fderiv ℝ (fun y => fun j => partialDeriv j u y) z (chartModelBasis E i) j = _
  change fderiv ℝ (fun y => fun j => partialDeriv j u y) z (chartModelBasis E i) j =
    centeredCoordinateConnectionAction Γ (centeredCoordinateDifferential u z)
      (chartModelBasis E i) j +
    centeredCoordinateMatrix (fun i j =>
      partialDeriv i (partialDeriv j u) z - ∑ k, Γ i j k * partialDeriv k u z)
      (chartModelBasis E i) j
  rw [fderiv_pi hd]
  simp only [ContinuousLinearMap.pi_apply, centeredCoordinateConnectionAction_apply,
    centeredCoordinateMatrix_apply, (chartModelBasis E).repr_self, Finsupp.single_apply]
  simp only [ite_mul, one_mul, zero_mul]
  change partialDeriv i (partialDeriv j u) z = _
  simp [centeredCoordinateDifferential]

section Chart
open Bundle Manifold
open scoped Manifold
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual differential of a smooth scalar in one fixed manifold chart
satisfies the connection system with its actual chart Hessian as forcing. -/
theorem centeredCoordinateDifferential_chart_system
    (g : SmoothRiemannianMetric I M) (p : M) (f : C^∞⟮I, M; ℝ⟯)
    {z : E} (hz : z ∈ interior (extChartAt I p).target) :
    fderiv ℝ (centeredCoordinateDifferential (scalarOnE (I := I) p f)) z =
      centeredCoordinateConnectionAction
        (fun i j k => chartChristoffel g p i j k z)
        (centeredCoordinateDifferential (scalarOnE (I := I) p f) z) +
      centeredCoordinateMatrix (fun i j =>
        chartHessianTensor g p f i j ((extChartAt I p).symm z)) := by
  have hu : ContDiffAt ℝ ∞ (scalarOnE (I := I) p f) z :=
    ((scalarOnE_contDiffOn p f.contMDiff).mono interior_subset).contDiffAt
      (isOpen_interior.mem_nhds hz)
  have hh : (fun i j => chartHessianTensor g p f i j ((extChartAt I p).symm z)) =
      (fun i j => partialDeriv i (partialDeriv j (scalarOnE (I := I) p f)) z -
        ∑ k, chartChristoffel g p i j k z * partialDeriv k (scalarOnE (I := I) p f) z) := by
    funext i j
    rw [chartHessianTensor_def, (extChartAt I p).right_inv (interior_subset hz),
      chartIteratedPartialDeriv_def]
  rw [hh]
  exact centeredCoordinateDifferential_system _ hu _

end Chart
end RicciFlow.VolumeDichotomy
