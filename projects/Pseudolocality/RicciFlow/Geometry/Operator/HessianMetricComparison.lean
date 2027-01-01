/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Connection.Convergence.DifferenceDerivativeBound
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds
import DifferentialGeometry.Geometry.Operator.LaplacianRegularity

/-! # Two-sided derivative control under actual first-order metric comparison -/
set_option autoImplicit false
noncomputable section
open Bundle Set DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual squared gradient transforms contravariantly under a one-sided
metric comparison. No differentiability beyond the canonical derivative is needed. -/
theorem gradient_sq_le_of_metric_lower
    (g₀ g : SmoothRiemannianMetric I M) (f : M → ℝ) (x : M)
    {Λ C : ℝ} (hΛ : 0 ≤ Λ)
    (hmetric : ∀ v : TangentSpace I x, g₀.inner x v v ≤ Λ * g.inner x v v)
    (hgrad : g₀.inner x (gradientFun g₀ f x) (gradientFun g₀ f x) ≤ C) :
    g.inner x (gradientFun g f x) (gradientFun g f x) ≤ Λ * C := by
  let v := gradientFun g f x
  have hC : 0 ≤ C := (metric_inner_self_nonneg g₀ x _).trans hgrad
  have heq : g.inner x v v = g₀.inner x (gradientFun g₀ f x) v := by
    rw [inner_gradientFun, inner_gradientFun]
  have hs := SmoothRiemannianMetric.metric_inner_cauchy_schwarz_sq g₀ x
    (gradientFun g₀ f x) v
  rw [← heq] at hs
  have hb := (mul_le_mul hgrad (hmetric v) (metric_inner_self_nonneg g₀ x _) hC)
  have hq := metric_inner_self_nonneg g x v
  change g.inner x v v ≤ Λ * C
  by_cases hz : g.inner x v v = 0
  · rw [hz]
    exact mul_nonneg hΛ hC
  · have hp : 0 < g.inner x v v := lt_of_le_of_ne hq (Ne.symm hz)
    apply (mul_le_mul_iff_left₀ hp).mp
    calc
      _ = (g.inner x v v) ^ 2 := by ring
      _ ≤ C * (Λ * g.inner x v v) := hs.trans hb
      _ = (Λ * C) * g.inner x v v := by ring

variable [I.Boundaryless] [T2Space M]

/-- A two-sided reference Hessian bound transfers to an actually comparable
metric, with the connection-difference cost controlled by its first metric jet.
The conclusion is an absolute quadratic-form bound, not an upper-support bound. -/
theorem abs_hessian_le_of_metric_first_order
    (g₀ g : SmoothRiemannianMetric I M) {Λ C C₁ : ℝ}
    (hΛ : 1 ≤ Λ) (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁)
    (hequiv : MetricUniformEquivalentOn (I := I) univ g₀ g Λ)
    (hjet : MetricCovDerivOrderBoundOn (I := I) univ 1 g g₀ C₁)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : M)
    (hgrad : g₀.inner x (gradientFun g₀ f x) (gradientFun g₀ f x) ≤ C)
    (hhess : ∀ v : TangentSpace I x, |hessFun g₀ f x v v| ≤ C * g₀.inner x v v)
    (v : TangentSpace I x) :
    |hessFun g f x v v| ≤
      (C * Λ + Real.sqrt C * ((3 / 2 : ℝ) * Λ ^ 3 * C₁ * Λ)) * g.inner x v v := by
  let A : ℝ := (3 / 2 : ℝ) * Λ ^ 3 * C₁
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  let Dv : TangentSpace I x :=
    (CovariantDerivative.difference (LeviCivita g) (LeviCivita g₀) x v) v
  have hv0 := metric_inner_self_nonneg g₀ x v
  have hv : g₀.inner x v v ≤ Λ * g.inner x v v :=
    ((metricUniformEquivalentOn_symm hequiv).2 x (mem_univ x) v).2
  have hD : Real.sqrt (g₀.inner x Dv Dv) ≤ A * (Λ * g.inner x v v) := by
    have hd := connectionDifference_gJet_le hequiv hjet (mem_univ x) v v
    change Real.sqrt (g₀.inner x Dv Dv) ≤ _ at hd
    calc
      _ ≤ A * Real.sqrt (g₀.inner x v v) * Real.sqrt (g₀.inner x v v) := hd
      _ = A * g₀.inner x v v := by rw [mul_assoc, ← pow_two, Real.sq_sqrt hv0]
      _ ≤ A * (Λ * g.inner x v v) := mul_le_mul_of_nonneg_left hv hA
  have hdf : |mvfderiv (I := I) f x Dv| ≤ Real.sqrt C * (A * (Λ * g.inner x v v)) := by
    rw [← inner_gradientFun g₀ f x Dv]
    exact (SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic g₀ x _ _).trans
      (mul_le_mul (Real.sqrt_le_sqrt hgrad) hD (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hdiff := hessFun_sub_eq_neg_mvfderiv_connectionDifference g g₀ isOpen_univ
    hf.contMDiffOn (mem_univ x) v v
  change hessFun g f x v v - hessFun g₀ f x v v = -mvfderiv (I := I) f x Dv at hdiff
  have hh0 := (hhess v).trans (mul_le_mul_of_nonneg_left hv hC)
  have heq : hessFun g f x v v = hessFun g₀ f x v v - mvfderiv (I := I) f x Dv := by
    linarith
  rw [heq, sub_eq_add_neg]
  apply (abs_add_le _ _).trans
  rw [abs_neg]
  exact (add_le_add hh0 hdf).trans_eq (by dsimp only [A]; ring)

/-- The actual Laplacian has an absolute dimensional bound from a two-sided
quadratic Hessian estimate, using an actual metric-orthonormal basis. -/
theorem abs_laplacian_le_of_hessian_quadratic_bound
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {C : ℝ} (x : M)
    (hhess : ∀ v : TangentSpace I x, |hessFun g f x v v| ≤ C * g.inner x v v) :
    |laplacian (LeviCivita g) g f x| ≤ (Module.finrank ℝ E : ℝ) * C := by
  classical
  obtain ⟨basis, hON⟩ := exists_orthonormal_basis (I := I) g x
  have hinv : MetricInverseInBasis g x basis
      (identityInvMetric (Idx := Fin (Module.finrank ℝ (TangentSpace I x)))) :=
    metricInverseInBasis_of_orthonormal g basis hON
  have hlap : laplacian (LeviCivita g) g f x =
      ∑ i : Fin (Module.finrank ℝ (TangentSpace I x)), hessFun g f x (basis i) (basis i) := by
    rw [lap_eq_hess_on g isOpen_univ hf.contMDiffOn (mem_univ x),
      metricTracePair0SAt_eq_sum_basis g basis
        (identityInvMetric (Idx := Fin (Module.finrank ℝ (TangentSpace I x)))) hinv
        (hessTensorAt g f x)]
    simp only [hessTensorAt_apply, identityInvMetric, diagonalInvMetric]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Ne.symm hji]
    · simp
  rw [hlap]
  calc
    _ ≤ ∑ i : Fin (Module.finrank ℝ (TangentSpace I x)),
        |hessFun g f x (basis i) (basis i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (Module.finrank ℝ (TangentSpace I x)), C := by
      apply Finset.sum_le_sum
      intro i _
      have hh := hhess (basis i)
      simpa only [show g.inner x (basis i) (basis i) = 1 by simpa using hON i i, mul_one]
        using hh
    _ = (Module.finrank ℝ E : ℝ) * C := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rfl

end RicciFlow.Geometry.Operator
