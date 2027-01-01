/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedBianchiPrincipalCoefficient
import DifferentialGeometry.Geometry.Operator.OrthonormalTrace
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds

/-! # Physical first-order bounds for the genuine Bianchi scalar coefficient -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A physical unit-direction scalar derivative is bounded by the intrinsic gradient norm. -/
theorem bianchi_unit_directional_derivative_le_gradient
    (g : SmoothRiemannianMetric I M) (w : M → ℝ) (x : M) (V : TangentSpace I x)
    (hV : g.inner x V V = 1) :
    |mvfderiv I w x V| ≤ Real.sqrt (normGradSqFun g w x) := by
  rw [← inner_gradientFun g w x V]
  change |g.inner x (gradFun g w x) V| ≤
    Real.sqrt (g.inner x (gradFun g w x) (gradFun g w x))
  have hc := g.metric_inner_cauchy_schwarz_sq x (gradFun g w x) V
  rw [hV, mul_one] at hc
  simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hc

/-- The exact coefficient germ has a uniform physical unit-direction derivative
bound in terms of the natural dw/db norm bounds and denominator separation. -/
theorem bianchi_horizontal_coefficient_unit_derivative_bound
    (g : SmoothRiemannianMetric I M) (w b α : C^∞⟮I, M; ℝ⟯) (x : M)
    (δ W₀ B₀ W₁ B₁ : ℝ) (hδ : 0 < δ) (hW₀ : 0 ≤ W₀) (hB₀ : 0 ≤ B₀)
    (hden : δ ≤ w x - b x / 2) (hw : |w x| ≤ W₀) (hb : |b x| ≤ B₀)
    (hW₁ : Real.sqrt (normGradSqFun g w x) ≤ W₁)
    (hB₁ : Real.sqrt (normGradSqFun g b x) ≤ B₁)
    (hα : (α : M → ℝ) =ᶠ[𝓝 x] fun y => 8 * w y / (w y - b y / 2))
    (V : TangentSpace I x) (hV : g.inner x V V = 1) :
    |mvfderiv I α x V| ≤ 4 * (W₀ * B₁ + B₀ * W₁) / δ ^ 2 := by
  have h := bianchi_horizontal_coefficient_derivative_abs_le w b α x δ W₀ B₀ hδ
    hden hw hb hα V
  have hdw := (bianchi_unit_directional_derivative_le_gradient g w x V hV).trans hW₁
  have hdb := (bianchi_unit_directional_derivative_le_gradient g b x V hV).trans hB₁
  exact h.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hdb hW₀) (mul_le_mul_of_nonneg_left hdw hB₀))
      (by norm_num)) (sq_nonneg _))

/-- The physical gradient of the actual coefficient is uniformly bounded in
dimension four. The factor two is the elementary four-component norm estimate. -/
theorem bianchi_horizontal_coefficient_gradient_bound
    (g : SmoothRiemannianMetric I M) (w b α : C^∞⟮I, M; ℝ⟯) (x : M)
    (basis : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (ho : ∀ i j, g.inner x (basis i) (basis j) = if i = j then 1 else 0)
    (δ W₀ B₀ W₁ B₁ : ℝ) (hδ : 0 < δ) (hW₀ : 0 ≤ W₀) (hB₀ : 0 ≤ B₀)
    (hden : δ ≤ w x - b x / 2) (hw : |w x| ≤ W₀) (hb : |b x| ≤ B₀)
    (hW₁ : Real.sqrt (normGradSqFun g w x) ≤ W₁)
    (hB₁ : Real.sqrt (normGradSqFun g b x) ≤ B₁)
    (hα : (α : M → ℝ) =ᶠ[𝓝 x] fun y => 8 * w y / (w y - b y / 2)) :
    Real.sqrt (normGradSqFun g α x) ≤ 8 * (W₀ * B₁ + B₀ * W₁) / δ ^ 2 := by
  let K := 4 * (W₀ * B₁ + B₀ * W₁) / δ ^ 2
  have hW₁nn : 0 ≤ W₁ := (Real.sqrt_nonneg _).trans hW₁
  have hB₁nn : 0 ≤ B₁ := (Real.sqrt_nonneg _).trans hB₁
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hi (i : Fin 4) : |mvfderiv I α x (basis i)| ≤ K :=
    bianchi_horizontal_coefficient_unit_derivative_bound g w b α x δ W₀ B₀ W₁ B₁
      hδ hW₀ hB₀ hden hw hb hW₁ hB₁ hα (basis i) (by simpa using ho i i)
  have hsum : normGradSqFun g α x ≤ 4 * K ^ 2 := by
    change g.inner x (gradFun g α x) (gradFun g α x) ≤ _
    rw [inner_gradFun_self_eq_sum_sq g α x basis ho]
    calc
      _ ≤ ∑ _i : Fin 4, K ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        have hs := (sq_le_sq₀ (abs_nonneg _) hK).2 (hi i)
        simpa only [sq_abs] using hs
      _ = _ := by norm_num
  have hsqrt : Real.sqrt (4 * K ^ 2) = 2 * K := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), Real.sqrt_sq_eq_abs, abs_of_nonneg hK]
    norm_num
  have hroot := Real.sqrt_le_sqrt hsum
  rw [hsqrt] at hroot
  exact hroot.trans_eq (by dsimp [K]; ring)

end RicciFlow.VolumeDichotomy
