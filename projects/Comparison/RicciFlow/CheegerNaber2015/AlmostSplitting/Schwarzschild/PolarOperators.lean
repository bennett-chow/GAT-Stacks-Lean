/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Schwarzschild.IteratedConnection
import RicciFlow.Geometry.Operator.HessianFlux
import DifferentialGeometry.Geometry.Operator.Laplacian.LocalTrace

/-! # Intrinsic first and second scalar derivatives in the regular Schwarzschild chart -/

noncomputable section

open Bundle Manifold Set
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open scoped ContDiff Manifold

namespace DifferentialGeometry.Schwarzschild.Polar

def coordinateBasis {m : ℝ} (w : regular m) :
    Module.Basis (Fin 5) ℝ (TangentSpace 𝓘(ℝ, Coordinates) w) :=
  (EuclideanSpace.basisFun (Fin 5) ℝ).toBasis

theorem coordinateBasis_apply {m : ℝ} (w : regular m) (i : Fin 5) :
    coordinateBasis w i = field m i w := by
  rw [field_apply]
  exact EuclideanSpace.basisFun_apply _ _ _

def coeff {m : ℝ} (w : regular m) (i : Fin 5) := diag m i (w.val 0) (w.val 2)

theorem coeff_pos {m : ℝ} (hm : 0 < m) (w : regular m) (i : Fin 5) : 0 < coeff w i :=
  diag_pos hm w.property.1 w.property.2 i

theorem coordinate_inverse {m : ℝ} (hm : 0 < m) (w : regular m) :
    MetricInverseInBasis (polarMetric hm) w (coordinateBasis w)
      (fun i j => if i = j then (coeff w i)⁻¹ else 0) := by
  intro i j
  simp_rw [coordinateBasis_apply,polarMetric_inner_fields]
  change ((∑ k, (if i = k then (coeff w i)⁻¹ else 0) * (if j = k then coeff w j else 0)) =
    (if i = j then 1 else 0)) ∧ ((∑ k, (if k = i then coeff w k else 0) *
      (if k = j then (coeff w k)⁻¹ else 0)) = (if i = j then 1 else 0))
  by_cases h : i = j
  · subst j
    simp [ite_mul,mul_ite,(coeff_pos hm w i).ne']
  · simp [ite_mul,mul_ite,h,Ne.symm h]

def partialField {m : ℝ} (f : regular m → ℝ) (i : Fin 5) (w : regular m) :=
  mvfderiv (I := 𝓘(ℝ, Coordinates)) f w (field m i w)

theorem differential_eq_sum {m : ℝ} (f : regular m → ℝ) (w : regular m)
    (v : TangentSpace 𝓘(ℝ, Coordinates) w) :
    mvfderiv (I := 𝓘(ℝ, Coordinates)) f w v =
      ∑ k, (show Coordinates from v) k * partialField f k w := by
  conv_lhs => rw [← (coordinateBasis w).sum_repr v]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul,coordinateBasis_apply]
  rfl

theorem hessFun_coordinate {m : ℝ} (hm : 0 < m)
    (f : C^∞⟮𝓘(ℝ, Coordinates), regular m; ℝ⟯) (w : regular m) (i j : Fin 5) :
    hessFun (polarMetric hm) f w (field m i w) (field m j w) =
      partialField (partialField f j) i w -
        ∑ l, gamma m l i j (w.val 0) (w.val 2) * partialField f l w := by
  have h := mvfderiv_directionalDerivative_eq_hessian_add (polarMetric hm) f
    (basisSection m j) w (field m i w)
  change partialField (partialField f j) i w =
    hessFun (polarMetric hm) f w (field m i w) (field m j w) +
    mvfderiv (I := 𝓘(ℝ, Coordinates)) f w
      ((LeviCivita (polarMetric hm) (field m j) w) (field m i w)) at h
  rw [differential_eq_sum] at h
  simp_rw [leviCivita_field_coord] at h
  linarith

theorem gradient_coord {m : ℝ} (hm : 0 < m) (f : regular m → ℝ) (w : regular m) (i : Fin 5) :
    (show Coordinates from gradFun (polarMetric hm) f w) i = partialField f i w / coeff w i := by
  apply (eq_div_iff (coeff_pos hm w i).ne').mpr
  rw [mul_comm]
  change diag m i (w.val 0) (w.val 2) * _ = _
  erw [← polarMetric_inner_field_right hm w _ i,inner_gradFun]
  rfl

theorem gradient_pairing_coordinate {m : ℝ} (hm : 0 < m) (f h : regular m → ℝ)
    (w : regular m) : (polarMetric hm).inner w (gradFun (polarMetric hm) f w)
      (gradFun (polarMetric hm) h w) =
    ∑ i, partialField f i w * partialField h i w / coeff w i := by
  rw [inner_gradFun]
  change mvfderiv (I := 𝓘(ℝ, Coordinates)) f w _ = _
  rw [differential_eq_sum]
  simp_rw [gradient_coord]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem laplacian_coordinate {m : ℝ} (hm : 0 < m)
    (f : C^∞⟮𝓘(ℝ, Coordinates), regular m; ℝ⟯) (w : regular m) :
    laplacian (LeviCivita (polarMetric hm)) (polarMetric hm) f w =
      ∑ i, hessFun (polarMetric hm) f w (field m i w) (field m i w) / coeff w i := by
  rw [lap_eq_hess_on _ isOpen_univ f.contMDiff.contMDiffOn (mem_univ w),
    metricTracePair0SAt_eq_sum_basis _ _ _ (coordinate_inverse hm w)]
  simp [ite_mul,coordinateBasis_apply,div_eq_inv_mul]
  rfl

theorem hessian_energy_coordinate {m : ℝ} (hm : 0 < m) (f : regular m → ℝ) (w : regular m) :
    normSq0S (polarMetric hm) w 2 (hessTensorAt (polarMetric hm) f w) =
      ∑ i, ∑ j, (hessFun (polarMetric hm) f w (field m i w) (field m j w)) ^ 2 /
        (coeff w i * coeff w j) := by
  rw [normSq0S_two_eq_coord _ _ _ _ (coordinate_inverse hm w)]
  have ht (i j : Fin 5) :
      hessTensorAt (polarMetric hm) f w
        (fun a : Fin 2 => if a = 0 then coordinateBasis w i else coordinateBasis w j) =
      hessFun (polarMetric hm) f w (field m i w) (field m j w) := by
    change hessTensorAt (polarMetric hm) f w (vec2 _ _) = _
    rw [hessTensorAt_apply,coordinateBasis_apply,coordinateBasis_apply]
  simp_rw [ht]
  simp only [ite_mul,mul_ite,zero_mul,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [div_eq_mul_inv,mul_inv_rev]
  ring

end DifferentialGeometry.Schwarzschild.Polar
