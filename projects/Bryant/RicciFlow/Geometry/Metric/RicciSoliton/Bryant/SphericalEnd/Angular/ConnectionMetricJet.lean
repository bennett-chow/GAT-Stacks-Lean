/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.ConnectionVariation
import DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.ConnectionDifferenceBounds

/-! # The first derivative of an angular metric in a fixed connection -/

set_option autoImplicit false
noncomputable section
open Bundle Set MeasureTheory
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology MeasureTheory

namespace BryantBlueprint.SphericalEnd

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

local notation "Metric" => SmoothRiemannianMetric I M
local notation "Fiber" => TangentSpace I
local notation "Field" => Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞)

/-- Metric compatibility expresses the derivative in the fixed connection
as the sum of the two insertions of the difference tensor. -/
theorem metricCovDeriv_one_eq_connectionDifference (g R : Metric) (x : M) (v w z : Fiber x) :
    metricCovDeriv g R 1 x (Fin.cons v (vec2 w z)) =
      g.inner x (CovariantDerivative.difference (LeviCivita g) (LeviCivita R) x w v) z +
        g.inner x w (CovariantDerivative.difference (LeviCivita g) (LeviCivita R) x z v) := by
  have he := lapDiffFlux_eval g R (metricTensorField g) x v (vec2 w z)
  have hl := congrArg (fun T : Field 3 => T x (Fin.cons v (vec2 w z))) (nabla2_metric1 g R)
  change metricCovDeriv g R 1 x (Fin.cons v (vec2 w z)) =
    -(lapDiffFlux g R (metricTensorField g) x (Fin.cons v (vec2 w z))) at hl
  rw [hl, he, neg_neg, Fin.sum_univ_two]
  simp [metricTensorField_apply, vec2, metricCov, LeviCivita]

/-- A bilinear operator bound for the difference of connections gives a
Hilbert–Schmidt norm bound for the full first derivative of the metric. -/
theorem metricCovDerivNorm_one_le_of_connectionDifference {g R : Metric} {C B : ℝ}
    {K : Set M} (hequiv : MetricUniformEquivalentOn K R g C) {x : M} (hx : x ∈ K)
    (hB : 0 ≤ B) (hconn : ∀ w v : Fiber x,
      metricLength R x (CovariantDerivative.difference (LeviCivita g) (LeviCivita R) x w v) ≤
        B * metricLength R x w * metricLength R x v) :
    metricCovDerivNorm 1 g R x ≤ √((Module.finrank ℝ E : ℝ)^3) * (2 * C * B) := by
  classical
  obtain ⟨basis, hON⟩ := exists_orthonormal_basis (I := I) R x
  have hu (i) : metricLength R x (basis i) = 1 := by simp [metricLength, hON]
  have hC := zero_le_one.trans hequiv.1
  let A := CovariantDerivative.difference (LeviCivita g) (LeviCivita R) x
  have hinner (i j k) : |g.inner x (A (basis i) (basis j)) (basis k)| ≤ C * B := by
    have hA := hconn (basis i) (basis j)
    rw [hu, hu, mul_one, mul_one] at hA
    have hc := metricLength_comparison hequiv hx
    calc
      _ ≤ metricLength g x (A (basis i) (basis j)) * metricLength g x (basis k) :=
        Geometry.Riemannian.abs_inner_le_sqrt_mul_sqrt g x _ _
      _ ≤ (√C * B) * (√C * 1) := by
        apply mul_le_mul _ _ (metricLength_nonneg ..) (by positivity)
        · exact (hc _).1.trans (mul_le_mul_of_nonneg_left hA (Real.sqrt_nonneg _))
        · simpa only [hu] using (hc (basis k)).1
      _ = C * B := by linear_combination B * Real.sq_sqrt hC
  have hb (slots : Fin 3 → Fin (Module.finrank ℝ (Fiber x))) :
      |component0S (I := I) basis (metricCovDeriv g R 1 x) slots| ≤ 2 * C * B := by
    have hv : (fun j => basis (slots j)) =
        Fin.cons (basis (slots 0)) (vec2 (basis (slots 1)) (basis (slots 2))) := by
      funext j
      fin_cases j <;> rfl
    rw [component0S_apply]
    change |(metricCovDeriv g R 1 x) (fun j => basis (slots j))| ≤ _
    rw [hv, metricCovDeriv_one_eq_connectionDifference, g.symm x (basis (slots 1))]
    apply (abs_add_le ..).trans
    linarith only [hinner (slots 1) (slots 0) (slots 2), hinner (slots 2) (slots 0) (slots 1)]
  have hn := sqrt_normSq0S_le_card_of_component_bound R x 3 basis
    (metricInverseInBasis_of_orthonormal R basis hON) (metricCovDeriv g R 1 x) (2*C*B)
    (by positivity) hb
  simpa [metricCovDerivNorm, show Module.finrank ℝ (Fiber x) = Module.finrank ℝ E from rfl] using hn

/-- Integrability of the first intrinsic spatial derivative of the metric speed
gives a uniform first-derivative estimate relative to the metric at time `a`.
The same bound applies to every spatial point of `K` and every time in the ray. -/
theorem metricCovDerivOrderBoundOn_one_of_integrable_speedGradient
    [BoundarylessManifold I M] (g : ℝ → Metric) (h : ℝ → Field 2)
    {a C : ℝ} {K : Set M} {e : ℝ → ℝ}
    (hderiv : ∀ t ≥ a, ∀ x v w,
      HasDerivAt (fun s => (g s).inner x v w) (h t x (vec2 v w)) t)
    (hsmooth : ∀ t ≥ a, ∀ (Y Z : ContMDiffSection I E ∞ (Fiber)), ∀ x,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2
        (fun p : ℝ × M => (g p.1).inner p.2 (Y p.2) (Z p.2)) (t, x))
    (hequiv : ∀ t ≥ a, MetricUniformEquivalentOn K (g a) (g t) C)
    (hgrad : ∀ t ≥ a, ∀ x ∈ K, metricSpeedGradientNorm (g t) (h t) x ≤ e t)
    (hint : IntegrableOn e (Ici a)) :
    ∀ b ≥ a, MetricCovDerivOrderBoundOn K 1 (g b) (g a)
      (√((Module.finrank ℝ E : ℝ)^3) * (2 * C * (3 / 2 * √C ^ 3 * (∫ t in Ici a, e t)))) := by
  intro b hab x hx
  have hpos (t : ℝ) (ht : a ≤ t) : 0 ≤ e t := (Real.sqrt_nonneg _).trans (hgrad t ht x hx)
  have hp : 0 ≤ᵐ[volume.restrict (Ici a)] e := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht using hpos t ht
  have hI : 0 ≤ (∫ t in Ici a, e t) := integral_nonneg_of_ae hp
  have hpart : (∫ t in a..b, e t) ≤ (∫ t in Ici a, e t) := by
    rw [intervalIntegral.integral_of_le hab]
    exact setIntegral_mono_set hint hp (.of_forall fun _ ht => ht.1.le)
  apply metricCovDerivNorm_one_le_of_connectionDifference (hequiv b hab) hx (by positivity)
  intro w v
  have hconn := connectionDifference_length_le_integral g h (g a) hab
    (fun t ht => hderiv t ht.1) (fun t ht => hsmooth t ht.1)
    (fun t ht => hequiv t ht.1) (fun t ht => hgrad t ht.1)
    (hint.mono_set Icc_subset_Ici_self) hx w v
  exact hconn.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpart (by positivity)) (metricLength_nonneg ..))
    (metricLength_nonneg ..))

end BryantBlueprint.SphericalEnd
