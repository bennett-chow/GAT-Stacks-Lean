/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Schwarzschild.IteratedConnection
import RicciFlow.CheegerNaber2015.AlmostSplitting.Schwarzschild.PolarRicci
import DifferentialGeometry.Geometry.Curvature.LocalPullbackRicci

/-! # Ricci flatness in the native regular Schwarzschild chart -/

noncomputable section

open Bundle Manifold Set TopologicalSpace
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace DifferentialGeometry.Schwarzschild.Polar

theorem gamma_swap (m : ℝ) (k i j : Fin 5) : gamma m k i j = gamma m k j i := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;> rfl

theorem coordDeriv_trace_eq_sum {m : ℝ} (hm : 0 < m) (w : regular m) (i j : Fin 5) :
    coordDeriv j (traceGamma m i) (w.val 0) (w.val 2) =
      ∑ k, coordDeriv j (gamma m k i k) (w.val 0) (w.val 2) := by
  have hf (k : Fin 5) : DifferentiableAt ℝ (liftField (gamma m k i k)) w.val :=
    ((contDiffOn_lift_gamma hm k i k).contDiffAt
      ((regular m).isOpen.mem_nhds w.property)).differentiableAt (by simp)
  have ht : DifferentiableAt ℝ (liftField (traceGamma m i)) w.val :=
    DifferentiableAt.fun_sum (u := Finset.univ) fun k _ => hf k
  rw [← mvfderiv_liftField _ w ht]
  change mvfderiv (I := 𝓘(ℝ, Coordinates)) (fun y : regular m =>
    ∑ k, liftField (gamma m k i k) y.val) w (axis j) = _
  rw [mvfderiv_finset_sum_apply_at _ (fun k (y : regular m) => liftField (gamma m k i k) y.val)
    (axis j) (fun k _ => (gammaFn hm k i k).contMDiff.mdifferentiableAt (by simp))]
  exact Finset.sum_congr rfl (fun k _ => mvfderiv_liftField _ w (hf k) j)

private theorem curvature_diagonal {m : ℝ} (hm : 0 < m) (w : regular m) (k i j : Fin 5) :
    (show Coordinates from (riemannOp (LeviCivita (polarMetric hm)) w
      (field m k w) (field m j w) (field m i w))) k =
      (coordDeriv k (gamma m k i j) (w.val 0) (w.val 2) -
        coordDeriv j (gamma m k i k) (w.val 0) (w.val 2)) +
        ∑ l, (gamma m k k l (w.val 0) (w.val 2) * gamma m l i j (w.val 0) (w.val 2) -
          gamma m k j l (w.val 0) (w.val 2) * gamma m l i k (w.val 0) (w.val 2)) := by
  rw [riemannOp_apply_smooth (cov := LeviCivita (polarMetric hm)) (contMDiff_field m k)
    (contMDiff_field m j) (contMDiff_field m i),riemannSec_def,bracket_field,map_zero,sub_zero]
  change (show Coordinates from nabla hm k (nabla hm j (basisSection m i)) w) k -
    (show Coordinates from nabla hm j (nabla hm k (basisSection m i)) w) k = _
  rw [iterated_nabla_coord,iterated_nabla_coord,Finset.sum_sub_distrib]
  simp_rw [gamma_swap m _ j i,gamma_swap m _ k i]
  simp only [mul_comm]
  ring

theorem ricciTensor_field_eq_zero {m : ℝ} (hm : 0 < m) (w : regular m) (i j : Fin 5) :
    ricciTensor (polarMetric hm) w (field m j w) (field m i w) = 0 := by
  let b : Module.Basis (Fin 5) ℝ (TangentSpace 𝓘(ℝ, Coordinates) w) :=
    (EuclideanSpace.basisFun (Fin 5) ℝ).toBasis
  calc
    _ = ∑ k, (show Coordinates from riemannOp (LeviCivita (polarMetric hm)) w
          (field m k w) (field m j w) (field m i w)) k := by
      rw [ricciTensor_apply,LinearMap.trace_eq_matrix_trace ℝ b,Matrix.trace]
      apply Finset.sum_congr rfl
      intro k _
      rw [Matrix.diag_apply,LinearMap.toMatrix_apply,ricciEndo_apply]
      rw [show b k = field m k w by
        rw [field_apply]; exact EuclideanSpace.basisFun_apply _ _ _]
      rfl
    _ = ricciCoeff m i j (w.val 0) (w.val 2) := by
      simp_rw [curvature_diagonal hm w]
      rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,ricciCoeff,coordDeriv_trace_eq_sum hm w]
    _ = 0 := ricciCoeff_eq_zero hm w.property.1 w.property.2 i j

theorem ricciTensor_polarMetric {m : ℝ} (hm : 0 < m) (w : regular m)
    (u v : TangentSpace 𝓘(ℝ, Coordinates) w) : ricciTensor (polarMetric hm) w u v = 0 := by
  have h (z : TangentSpace 𝓘(ℝ, Coordinates) w) :
      z = ∑ k, (show Coordinates from z) k • field m k w := by
    let b : Module.Basis (Fin 5) ℝ (TangentSpace 𝓘(ℝ, Coordinates) w) :=
      (EuclideanSpace.basisFun (Fin 5) ℝ).toBasis
    calc
      _ = ∑ i, b.repr z i • b i := (b.sum_repr z).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k _
        rw [show b k = field m k w by
          rw [field_apply]; exact EuclideanSpace.basisFun_apply _ _ _]
        rfl
  rw [h u,h v]
  simp only [map_sum,map_smul,sum_apply,smul_apply,
    ricciTensor_field_eq_zero hm w,smul_zero,Finset.sum_const_zero]

/-- Every original Cartesian metric tangent pair has zero Ricci curvature
at every point covered by the regular polar coordinates. -/
theorem ricciTensor_chartMap {m : ℝ} (hm : 0 < m) (w : regular m)
    (u v : TangentSpace 𝓘(ℝ, Model) (chartMap m w)) :
    ricciTensor (metric m hm) (chartMap m w) u v = 0 := by
  let : LocallyCompactSpace (regular m) := (regular m).isOpen.locallyCompactSpace
  let e := (chartMap_isLocalDiffeomorph hm).mfderivToContinuousLinearEquiv
    (by decide : (∞ : WithTop ℕ∞) ≠ 0) w
  obtain ⟨a, rfl⟩ := e.surjective u
  obtain ⟨b, rfl⟩ := e.surjective v
  exact (ricciTensor_localPullMetric (metric m hm) (chartMap m) (chartMap_isLocalDiffeomorph hm)
    w a b).symm.trans (ricciTensor_polarMetric hm w a b)

end DifferentialGeometry.Schwarzschild.Polar
