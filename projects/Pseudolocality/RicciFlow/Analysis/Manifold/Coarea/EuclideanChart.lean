/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.Coarea.JacobianDensity
import RicciFlow.Analysis.Calculus.Inverse.CoordinateDifferential
import RicciFlow.Analysis.Integration.Measure.EuclideanSlicing
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.MeasureTheory.Function.Jacobian

/-! # Exact local Euclidean scalar coarea density -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace RicciFlow.Analysis.Manifold.Coarea
private local instance (n : ℕ) : MeasurableSpace (EuclideanSpace ℝ (Fin n)) := borel _
private local instance (n : ℕ) : BorelSpace (EuclideanSpace ℝ (Fin n)) := ⟨rfl⟩

/-- Tangential volume density of the actual inverse scalar chart. -/
def levelChartDensity {n : ℕ}
    (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (n + 1)))
      (EuclideanSpace ℝ (Fin (n + 1)))) (y : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  Real.sqrt (Matrix.of fun i j : Fin n => inner ℝ
    (fderiv ℝ e.symm y (EuclideanSpace.single i.succ 1))
    (fderiv ℝ e.symm y (EuclideanSpace.single j.succ 1))).det

/-- The actual inverse-chart Jacobian times the actual gradient norm equals
the tangential Gram density of that same inverse chart. -/
theorem abs_det_inverse_chart_mul_gradient {n : ℕ}
    (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (n + 1)))
      (EuclideanSpace ℝ (Fin (n + 1))))
    (he : ContDiffOn ℝ ∞ e e.source) (hei : ContDiffOn ℝ ∞ e.symm e.target)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hcoord : ∀ y ∈ e.target, f (e.symm y) = y 0)
    {y : EuclideanSpace ℝ (Fin (n + 1))} (hy : y ∈ e.target)
    (hf : DifferentiableAt ℝ f (e.symm y)) :
    |(fderiv ℝ e.symm y).toLinearMap.det| * ‖gradient f (e.symm y)‖ =
      Real.sqrt (Matrix.of fun i j : Fin n => inner ℝ
        (fderiv ℝ e.symm y (EuclideanSpace.single i.succ 1))
        (fderiv ℝ e.symm y (EuclideanSpace.single j.succ 1))).det := by
  let A := (LinearEquiv.ofBijective (fderiv ℝ e.symm y).toLinearMap
    (bijective_fderiv_of_smooth_partialHomeomorph e.symm hei he hy)).toContinuousLinearEquiv
  let B := (innerSL ℝ (E := EuclideanSpace ℝ (Fin (n + 1)))).toBilinForm
  have hA (v : EuclideanSpace ℝ (Fin (n + 1))) : A v = fderiv ℝ e.symm y v := rfl
  have hd := fderiv_scalar_comp_inverse_chart e hei hcoord hy hf
  have hh : inner ℝ (gradient f (e.symm y)) (A (EuclideanSpace.single 0 1)) = 1 := by
    rw [inner_gradient_left, hA]
    have h := congrArg (fun L => L (EuclideanSpace.single 0 1)) hd
    simpa using h
  have ht (i : Fin n) : inner ℝ (gradient f (e.symm y))
      (A (EuclideanSpace.single i.succ 1)) = 0 := by
    rw [inner_gradient_left, hA]
    have h := congrArg (fun L => L (EuclideanSpace.single i.succ 1)) hd
    simpa using h
  have hz : 0 < inner ℝ (gradient f (e.symm y)) (gradient f (e.symm y)) := by
    apply real_inner_self_pos.mpr
    intro hzero
    rw [hzero, inner_zero_left] at hh
    norm_num at hh
  have hB (v w : EuclideanSpace ℝ (Fin (n + 1))) : B v w = inner ℝ v w := by
    simp only [B, ContinuousLinearMap.toBilinForm_apply]
    exact _root_.innerSL_apply_apply ℝ v w
  have hbase : (Matrix.of fun i j : Fin (n + 1) =>
      B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) = 1 := by
    ext i j
    simp only [Matrix.of_apply, hB, ← EuclideanSpace.basisFun_apply,
      OrthonormalBasis.inner_eq_ite, Matrix.one_apply]
  have h := abs_det_mul_metric_density_mul_dual_norm B
    (fun v w => by rw [hB, hB]; exact (real_inner_comm v w).symm)
    (fun v => by rw [hB]; exact real_inner_self_nonneg)
    A (gradient f (e.symm y)) hh ht hz
  rw [hbase, Matrix.det_one, Real.sqrt_one, mul_one] at h
  have hAL : A.toLinearEquiv.toLinearMap = (fderiv ℝ e.symm y).toLinearMap := by
    apply LinearMap.ext
    intro v
    exact hA v
  simpa only [hAL, hB,
    real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _), hA] using h

/-- Source integrability gives integrability of the actual tangential density
in adapted coordinates, without an extra slice-integrability assumption. -/
theorem integrableOn_scalar_coarea_chart {n : ℕ}
    (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (n + 1)))
      (EuclideanSpace ℝ (Fin (n + 1))))
    (he : ContDiffOn ℝ ∞ e e.source) (hei : ContDiffOn ℝ ∞ e.symm e.target)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hcoord : ∀ y ∈ e.target, f (e.symm y) = y 0)
    (hf : DifferentiableOn ℝ f e.source) (w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (hw : IntegrableOn (fun x => w x * ‖gradient f x‖) e.source) :
    IntegrableOn (fun y => w (e.symm y) * levelChartDensity e y) e.target := by
  have hd (y : EuclideanSpace ℝ (Fin (n + 1))) (hy : y ∈ e.target) :
      HasFDerivAt e.symm (fderiv ℝ e.symm y) y :=
    (hei.contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp) |>.hasFDerivAt
  have hprod (y : EuclideanSpace ℝ (Fin (n + 1))) (hy : y ∈ e.target) :
      |(fderiv ℝ e.symm y).toLinearMap.det| * (w (e.symm y) * ‖gradient f (e.symm y)‖) =
        w (e.symm y) * levelChartDensity e y := by
    rw [mul_left_comm, abs_det_inverse_chart_mul_gradient e he hei hcoord hy
      ((hf (e.symm y) (e.map_target hy)).differentiableAt
        (e.open_source.mem_nhds (e.map_target hy)))]
    rfl
  have hi := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    e.open_target.measurableSet (fun y hy => (hd y hy).hasFDerivWithinAt)
    e.symm.injOn (fun x => w x * ‖gradient f x‖))
  have himage : e.symm '' e.target = e.source := e.symm.image_source_eq_target
  rw [himage] at hi
  apply (hi.mp hw).congr
  filter_upwards [ae_restrict_mem e.open_target.measurableSet] with y hy
  exact hprod y hy

/-- Local scalar coarea in a smooth adapted chart, with the actual inverse
Jacobian and tangential density. The integrability hypothesis is on the original
source integral; slice integrability is obtained by change of variables. -/
theorem integral_scalar_coarea_chart {n : ℕ}
    (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (n + 1)))
      (EuclideanSpace ℝ (Fin (n + 1))))
    (he : ContDiffOn ℝ ∞ e e.source) (hei : ContDiffOn ℝ ∞ e.symm e.target)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hcoord : ∀ y ∈ e.target, f (e.symm y) = y 0)
    (hf : DifferentiableOn ℝ f e.source) (w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (hw : IntegrableOn (fun x => w x * ‖gradient f x‖) e.source) :
    (∫ x in e.source, w x * ‖gradient f x‖) =
      ∫ s : ℝ, ∫ z : Fin n → ℝ,
        e.target.indicator (fun y => w (e.symm y) * levelChartDensity e y)
          (WithLp.toLp 2 (Fin.cons s z)) := by
  have hd (y : EuclideanSpace ℝ (Fin (n + 1))) (hy : y ∈ e.target) :
      HasFDerivAt e.symm (fderiv ℝ e.symm y) y :=
    (hei.contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp) |>.hasFDerivAt
  have hprod (y : EuclideanSpace ℝ (Fin (n + 1))) (hy : y ∈ e.target) :
      |(fderiv ℝ e.symm y).toLinearMap.det| * (w (e.symm y) * ‖gradient f (e.symm y)‖) =
        w (e.symm y) * levelChartDensity e y := by
    rw [mul_left_comm, abs_det_inverse_chart_mul_gradient e he hei hcoord hy
      ((hf (e.symm y) (e.map_target hy)).differentiableAt
        (e.open_source.mem_nhds (e.map_target hy)))]
    rfl
  have hiq := integrableOn_scalar_coarea_chart e he hei hcoord hf w hw
  have hc := integral_target_eq_integral_abs_det_fderiv_smul volume (f := e.symm) hd
    (fun x => w x * ‖gradient f x‖)
  change (∫ x in e.source, w x * ‖gradient f x‖) = _ at hc
  rw [hc]
  calc
    (∫ y in e.target, |(fderiv ℝ e.symm y).toLinearMap.det| •
        (w (e.symm y) * ‖gradient f (e.symm y)‖)) =
        ∫ y in e.target, w (e.symm y) * levelChartDensity e y := by
      apply setIntegral_congr_fun e.open_target.measurableSet
      intro y hy
      exact hprod y hy
    _ = ∫ s : ℝ, ∫ z : Fin n → ℝ,
        e.target.indicator (fun y => w (e.symm y) * levelChartDensity e y)
          (WithLp.toLp 2 (Fin.cons s z)) := by
      rw [← integral_indicator e.open_target.measurableSet]
      exact Integration.Measure.integral_eq_euclidean_slices
        ((integrable_indicator_iff e.open_target.measurableSet).mpr hiq)

/-- Every regular point of a smooth scalar function has an actual adapted chart
on which the local coarea formula holds for every integrable source observable.
This assembles the coordinate producer and its exact integration consumer. -/
theorem exists_scalar_coarea_chart {n : ℕ}
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hf : ContDiffOn ℝ ∞ f U) (hU : IsOpen U) (hx : x ∈ U)
    (hdf : fderiv ℝ f x ≠ 0) :
    ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (n + 1)))
        (EuclideanSpace ℝ (Fin (n + 1))),
      x ∈ e.source ∧ e.source ⊆ U ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ y ∈ e.target, f (e.symm y) = y 0) ∧
      ∀ w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
        IntegrableOn (fun y => w y * ‖gradient f y‖) e.source →
        (∫ y in e.source, w y * ‖gradient f y‖) =
          ∫ s : ℝ, ∫ z : Fin n → ℝ,
            e.target.indicator (fun y => w (e.symm y) * levelChartDensity e y)
              (WithLp.toLp 2 (Fin.cons s z)) := by
  obtain ⟨e, hxe, heU, he, hei, _, hcoord⟩ :=
    exists_scalar_euclidean_coordinates hf hU hx hdf
  refine ⟨e, hxe, heU, he, hei, hcoord, ?_⟩
  intro w hw
  exact integral_scalar_coarea_chart e he hei hcoord
    ((hf.differentiableOn (by simp)).mono heU) w hw

end RicciFlow.Analysis.Manifold.Coarea
