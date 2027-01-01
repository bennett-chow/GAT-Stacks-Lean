/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedAxialMixedCancellationPairing
import RicciFlow.VolumeDichotomy.SignedBianchiHorizontalError

/-! # The actual horizontal error for nonunit projected-gradient tests -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- A unit-vector bound on a genuine covector scales to every actual tangent
vector, including zero. This is used for the physical Bianchi test Z. -/
theorem axial_mixed_covector_bound_of_unit (g : SmoothRiemannianMetric I M)
    (x : M) (L : TangentSpace I x →ₗ[ℝ] ℝ) (A : ℝ)
    (hA : ∀ V, g.inner x V V = 1 → |L V| ≤ A) (V : TangentSpace I x) :
    |L V| ≤ A*Real.sqrt (g.inner x V V) := by
  by_cases hV : V = 0
  · simp [hV]
  let r := Real.sqrt (g.inner x V V)
  have hr : 0 < r := Real.sqrt_pos.mpr (g.pos x V hV)
  let U := r⁻¹ • V
  have hu : g.inner x U U = 1 := by
    dsimp [U]
    simp only [map_smul,_root_.smul_apply,smul_eq_mul]
    have hs : r^2 = g.inner x V V := Real.sq_sqrt (g.pos x V hV).le
    rw [← hs]
    field_simp [hr.ne']
  have hru : r • U = V := by dsimp [U]; rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  calc
    _ = r*|L U| := by rw [← hru,map_smul,smul_eq_mul,abs_mul,abs_of_pos hr]
    _ ≤ r*A := mul_le_mul_of_nonneg_left (hA U hu) hr.le
    _ = _ := by ring

/-- The physical ambient divergence/radial acceleration remainder scales by
|Z|, so the original unit-test theorem applies to the exact mixed operand. -/
theorem axial_mixed_horizontal_error_nonunit (g : SmoothRiemannianMetric I M)
    (ν : SmoothTangentField (I := I) (M := M)) (x : M) (b A : ℝ)
    (hA : ∀ V : TangentSpace I x, g.inner x V V = 1 →
      |covDiv0SField g (signedPlaneTensor g ν) x ![V] +
        (b/2)*g.inner x (projectedEvolutionFieldDerivative g ν ν x) V| ≤ A)
    (Z : TangentSpace I x) :
    |covDiv0SField g (signedPlaneTensor g ν) x ![Z] +
      (b/2)*g.inner x (projectedEvolutionFieldDerivative g ν ν x) Z| ≤
      A*Real.sqrt (g.inner x Z Z) := by
  let L : TangentSpace I x →ₗ[ℝ] ℝ :=
    (cotangentToDual (covDiv0SField g (signedPlaneTensor g ν) x)) +
      (b/2) • (g.inner x (projectedEvolutionFieldDerivative g ν ν x)).toLinearMap
  have heq (V : TangentSpace I x) : L V =
      covDiv0SField g (signedPlaneTensor g ν) x ![V] +
      (b/2)*g.inner x (projectedEvolutionFieldDerivative g ν ν x) V := by
    change covDiv0SField g (signedPlaneTensor g ν) x (fun _ : Fin 1 => V) +
      (b/2)*g.inner x (projectedEvolutionFieldDerivative g ν ν x) V = _
    have hv : (fun _ : Fin 1 => V) = ![V] := by funext i; fin_cases i; rfl
    rw [hv]
  have h := axial_mixed_covector_bound_of_unit g x L A (fun V hV => by rw [heq]; exact hA V hV) Z
  simpa only [heq] using h

end RicciFlow.VolumeDichotomy
