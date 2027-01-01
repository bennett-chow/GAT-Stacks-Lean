/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.TimeRegularity
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.TensorReference
import DifferentialGeometry.Geometry.Metric.Convergence.Time.Lipschitz
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral

/-! # Integration of a fixed covariant derivative of a metric family

We use Ziyang Qin's mixed derivative theorem and orthonormal component
description of the tensor norm. The estimate integrates a time-dependent speed
bound and holds for every finite order.
-/
set_option autoImplicit false
noncomputable section
open Bundle Set Filter MeasureTheory
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology

namespace BryantBlueprint.SphericalEnd
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompleteSpace E] [I.Boundaryless]
local notation "Metric" => SmoothRiemannianMetric I M
local notation "Fiber" => TangentSpace I
local notation "Field" => Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞)

/-- Differentiation in time commutes with every spatial derivative taken in the
fixed Levi-Civita connection. -/
theorem metricCovDeriv_hasDerivAt_of_metricSpeed (g : ℝ → Metric) (h : ℝ → Field 2)
    (R : Metric) (J : Set ℝ) (hJ : IsOpen J)
    (hderiv : ∀ t ∈ J, ∀ x v w,
      HasDerivAt (fun s => (g s).inner x v w) (h t x (vec2 v w)) t)
    (hsmooth : ∀ t ∈ J, ∀ (Y Z : ContMDiffSection I E ∞ Fiber), ∀ x,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => (g p.1).inner p.2 (Y p.2) (Z p.2)) (t, x))
    (q : ℕ) {t : ℝ} (ht : t ∈ J) (x : M) (v : Fin (q+2) → Fiber x) :
    HasDerivAt (fun r => metricCovDeriv (g r) R q x v) (covDerivOfField R (h t) q x v) t := by
  let A := fun t : ℝ => metricTensorField (g t)
  have hd (t : ℝ) (ht : t ∈ J) (x : M) (v : Fin 2 → Fiber x) :
      HasDerivWithinAt (fun s => A s x v) (h t x v) J t := by
    have hv : vec2 (v 0) (v 1) = v := by funext i; fin_cases i <;> rfl
    simpa only [A, metricTensorField_apply, hv] using
      (hderiv t ht x (v 0) (v 1)).hasDerivWithinAt (s := J)
  have hs (t : ℝ) (ht : t ∈ J) (x : M) (W : Fin 2 → ContMDiffSection I E ∞ Fiber) :
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => A p.1 p.2 (fun i => W i p.2)) (t,x) := by
    simpa only [A, metricTensorField_apply] using hsmooth t ht (W 0) (W 1) x
  have hswap := covDerivOfField_swapRegularity R A h J J Subset.rfl
    (fun {_} ht => hJ.mem_nhds ht) q hd
    (fun j _ W t ht x => (covDerivOfField_eval_contMDiffAt R A (hs t ht x) j W).of_le
      (by exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)))
    (fun j _ W s _ x => covDerivOfField_eval_mdiffAt R (A s) j W x)
    (fun j _ W s _ x => covDerivOfField_eval_mdiffAt R (h s) j W x)
  simpa only [metricCovDeriv_eq_covDerivOfField, A] using
    (covDerivOfField_eval_hasDerivWithinAt R A h J J q hd hswap q le_rfl t ht x v).hasDerivAt
      (hJ.mem_nhds ht)

private theorem abs_change_le_speed_integral {f e : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    {d : ℝ → ℝ} (hd : ∀ t ∈ Icc a b, HasDerivAt f (d t) t)
    (he : ∀ t ∈ Icc a b, |d t| ≤ e t) (hint : IntegrableOn e (Icc a b)) :
    |f b - f a| ≤ ∫ t in a..b, e t := by
  simpa only [Real.norm_eq_abs] using norm_sub_le_integral_of_norm_deriv_le_of_le hab
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
    (ae_of_all _ fun t ht => by rw [(hd t (Ioo_subset_Icc_self ht)).deriv, Real.norm_eq_abs]
                                exact he t (Ioo_subset_Icc_self ht))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hint)

omit [I.Boundaryless] in
/-- A variable radial speed estimate, tested in a fixed orthonormal frame.
The dimensional factor is uniform over the choice of reference metric. -/
theorem metricDerivNorm_le_speed_integral (g : ℝ → Metric) (h : ℝ → Field 2) (R : Metric)
    (q : ℕ) {a b : ℝ} (hab : a ≤ b) {e : ℝ → ℝ} (hint : IntegrableOn e (Icc a b))
    (x : M)
    (hd : ∀ t ∈ Icc a b, ∀ v : Fin (q+2) → Fiber x,
      HasDerivAt (fun r => metricCovDeriv (g r) R q x v) (covDerivOfField R (h t) q x v) t)
    (he : ∀ t ∈ Icc a b, tensor02CovDerivNormWith q (h t) R R x ≤ e t) :
    metricDerivNorm q (g b) (g a) R x ≤
      √((Module.finrank ℝ E : ℝ) ^ (q+2)) * ∫ t in a..b, e t := by
  classical
  obtain ⟨basis, hON⟩ := exists_orthonormal_basis R x
  have hinv := metricInverseInBasis_of_orthonormal R basis hON
  have hunit (i) : √(R.inner x (basis i) (basis i)) = 1 := by simp [hON]
  have hn : 0 ≤ ∫ t in a..b, e t := intervalIntegral.integral_nonneg hab fun t ht =>
    (Real.sqrt_nonneg _).trans (he t ht)
  have hcomp (slots : Fin (q+2) → Fin (Module.finrank ℝ (Fiber x))) :
      |component0S basis (metricDiffCovDerivAt q (g b) (g a) R x) slots| ≤ ∫ t in a..b, e t := by
    let w := fun i => basis (slots i)
    change |metricCovDeriv (g b) R q x w - metricCovDeriv (g a) R q x w| ≤ _
    apply abs_change_le_speed_integral hab (fun t ht => hd t ht w) _ hint
    intro t ht
    have hcs := abs_apply_le_norm0S R x (q+2) (covDerivOfField R (h t) q x) w
    have heq : tensor02CovDerivNormWith q (h t) R R x =
        √(normSq0S R x (q+2) (covDerivOfField R (h t) q x)) := by
      simp only [tensor02CovDerivNormWith, tensor02_cov_deriv_eq_cov_deriv_of_field]
    exact (by simpa only [w, hunit, Finset.prod_const_one, mul_one, ← heq] using hcs :
      |covDerivOfField R (h t) q x w| ≤ tensor02CovDerivNormWith q (h t) R R x).trans (he t ht)
  have hb := sqrt_normSq0S_le_card_of_component_bound R x (q+2) basis hinv
    (metricDiffCovDerivAt q (g b) (g a) R x) _ hn hcomp
  simpa [metricDerivNorm, show Module.finrank ℝ (Fiber x) = Module.finrank ℝ E from rfl] using hb

end BryantBlueprint.SphericalEnd
