import RicciFlow.CheegerNaber2015.SectionNorm.ZeroSet.Profile
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus

/-! Product and Young bounds for the test localizing to vanishing gradient energy. -/

noncomputable section
open Bundle Manifold Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry
open Geometry.Operator Analysis.CutoffProfile

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem sqrt_mul_sqrt_le_young {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < t) :
    Real.sqrt a * Real.sqrt b ≤ t * b + t⁻¹ * a := by
  have h := sq_nonneg (Real.sqrt a - t * Real.sqrt b)
  apply (mul_le_mul_iff_right₀ ht).mp
  rw [mul_add, ← mul_assoc t t⁻¹, mul_inv_cancel₀ ht.ne', one_mul]
  nlinarith only [h, Real.sq_sqrt ha, congrArg (t ^ 2 * ·) (Real.sq_sqrt hb),
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)) ht.le]

/-- The energy bound on the first factor controls a cutoff product by two
integrable level-layer energies with an arbitrary Young parameter. -/
theorem abs_inner_gradient_cutoff_product_le (g : SmoothRiemannianMetric I M)
    (u a φ : C^∞⟮I, M; ℝ⟯) {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) (x : M)
    (hφ : 0 ≤ φ x) (hu : normGradSqFun g u x ≤ a x) :
    |g.inner x (gradientFun g u x)
        (gradientFun g (fun y => φ y * scaled ε (a y)) x)| ≤
      (Real.sqrt (a x) * Real.sqrt (normGradSqFun g φ x)) * scaled ε (a x) +
        t * (φ x * slope ε (a x) * normGradSqFun g a x) +
        t⁻¹ * (φ x * (a x * slope ε (a x))) := by
  let θ := fun y => scaled ε (a y)
  have hθ : ContMDiff I 𝓘(ℝ, ℝ) ∞ θ := (scaled_contDiff ε).contMDiff.comp a.contMDiff
  have hgrad : gradientFun g θ x = -slope ε (a x) • gradientFun g a x := by
    rw [← deriv_scaled]
    exact gradientFun_comp g ((scaled_contDiff ε).differentiable (by simp) _)
      (a.contMDiff.mdifferentiableAt (by simp))
  have hpair (v : C^∞⟮I, M; ℝ⟯) :
      |g.inner x (gradientFun g u x) (gradientFun g v x)| ≤
        Real.sqrt (a x) * Real.sqrt (normGradSqFun g v x) :=
    (SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic g x _ _).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hu) (Real.sqrt_nonneg _))
  have hA := (hpair a).trans (sqrt_mul_sqrt_le_young
    ((normGradSqFun_nonneg g u x).trans hu) (normGradSqFun_nonneg g a x) ht)
  have hs := slope_nonneg hε (a x)
  have hθ0 : 0 ≤ θ x := (mem_Icc _).1
  have h1 := mul_le_mul_of_nonneg_left hA (mul_nonneg hφ hs)
  have h2 := mul_le_mul_of_nonneg_left (hpair φ) hθ0
  change |g.inner x (gradientFun g u x) (gradientFun g (fun y => φ y * θ y) x)| ≤ _
  rw [gradientFun_mul g (φ.contMDiff.mdifferentiableAt (by simp)) (hθ.mdifferentiableAt (by simp)),
    hgrad, map_add]
  simp only [map_smul, smul_eq_mul]
  apply (abs_add_le _ _).trans
  simp only [abs_mul, abs_neg, abs_of_nonneg hφ, abs_of_nonneg hs, abs_of_nonneg hθ0]
  change _ ≤ (Real.sqrt (a x) * Real.sqrt (normGradSqFun g φ x)) * θ x + _ + _
  linarith only [h1, h2]

end DifferentialGeometry
