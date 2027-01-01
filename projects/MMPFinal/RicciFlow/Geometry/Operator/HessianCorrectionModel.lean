/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.HessianCorrection

/-!
# Comparing the Hessian correction to a two-field model

The difference is expressed through actual scalar flux divergences and
covariant accelerations. Its energy has an explicit pointwise bound;
no field of unspecified error vectors is introduced.
-/

noncomputable section
open Bundle
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
/-- The correction-model difference has actual scalar divergence residuals as coefficients. -/
theorem pairedHessianCorrection_sub_model
    (g : SmoothRiemannianMetric I M) (m : M → ℝ) (w : C^∞⟮I, M; ℝ⟯)
    (B K : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (s t : M → ℝ) (x : M) :
    (1 / 2 : ℝ) •
      (((mvfderiv I w x (B x) + w x * weightedDivergence g m B x) • B x +
        w x • ((LeviCivita g).toFun B x (B x))) +
       ((mvfderiv I w x (K x) + w x * weightedDivergence g m K x) • K x +
        w x • ((LeviCivita g).toFun K x (K x)))) -
      (1 / 2 : ℝ) • (s x • B x + t x • K x) =
    (1 / 2 : ℝ) •
      (((weightedDivergence g m (multiplySmoothVectorField w B) x - s x) • B x +
        w x • ((LeviCivita g).toFun B x (B x))) +
       ((weightedDivergence g m (multiplySmoothVectorField w K) x - t x) • K x +
        w x • ((LeviCivita g).toFun K x (K x)))) := by
  rw [weightedDivergence_multiplySmoothVectorField,
    weightedDivergence_multiplySmoothVectorField]
  simp only [add_smul, sub_smul, smul_add, smul_sub]
  abel

/-- Actual divergence residuals and covariant accelerations bound the correction-model error. -/
theorem metric_energy_pairedHessianCorrection_sub_model_le
    (g : SmoothRiemannianMetric I M) (m : M → ℝ) (w : C^∞⟮I, M; ℝ⟯)
    (B K : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (s t : M → ℝ) (x : M) {W A : ℝ}
    (hw : |w x| ≤ W) (hB : g.inner x (B x) (B x) ≤ A ^ 2)
    (hK : g.inner x (K x) (K x) ≤ A ^ 2) :
    let Q := (1 / 2 : ℝ) •
      (((mvfderiv I w x (B x) + w x * weightedDivergence g m B x) • B x +
        w x • ((LeviCivita g).toFun B x (B x))) +
       ((mvfderiv I w x (K x) + w x * weightedDivergence g m K x) • K x +
        w x • ((LeviCivita g).toFun K x (K x))))
    let V := (1 / 2 : ℝ) • (s x • B x + t x • K x)
    g.inner x (Q - V) (Q - V) ≤
      A ^ 2 * ((weightedDivergence g m (multiplySmoothVectorField w B) x - s x) ^ 2 +
        (weightedDivergence g m (multiplySmoothVectorField w K) x - t x) ^ 2) +
      W ^ 2 * (g.inner x ((LeviCivita g).toFun B x (B x))
          ((LeviCivita g).toFun B x (B x)) +
        g.inner x ((LeviCivita g).toFun K x (K x))
          ((LeviCivita g).toFun K x (K x))) := by
  dsimp only
  rw [pairedHessianCorrection_sub_model]
  let eb := weightedDivergence g m (multiplySmoothVectorField w B) x - s x
  let ek := weightedDivergence g m (multiplySmoothVectorField w K) x - t x
  let db := (LeviCivita g).toFun B x (B x)
  let dk := (LeviCivita g).toFun K x (K x)
  have hsum (u v : TangentSpace I x) :
      g.inner x (u + v) (u + v) ≤ 2 * (g.inner x u u + g.inner x v v) := by
    have hn := metric_inner_self_nonneg g x (u - v)
    have hid : g.inner x (u + v) (u + v) + g.inner x (u - v) (u - v) =
        2 * (g.inner x u u + g.inner x v v) := by
      simp only [map_add, add_apply, map_sub, sub_apply]
      ring
    linarith
  have hb := hsum (eb • B x) (w x • db)
  have hk := hsum (ek • K x) (w x • dk)
  have hbk := hsum (eb • B x + w x • db) (ek • K x + w x • dk)
  rw [g.metric_inner_smul_self, g.metric_inner_smul_self] at hb hk
  have hw2 : w x ^ 2 ≤ W ^ 2 := by
    simpa only [sq_abs] using
      (sq_le_sq₀ (abs_nonneg (w x)) ((abs_nonneg (w x)).trans hw)).2 hw
  have hb1 := mul_le_mul_of_nonneg_left hB (sq_nonneg eb)
  have hk1 := mul_le_mul_of_nonneg_left hK (sq_nonneg ek)
  have hb2 := mul_le_mul_of_nonneg_right hw2 (metric_inner_self_nonneg g x db)
  have hk2 := mul_le_mul_of_nonneg_right hw2 (metric_inner_self_nonneg g x dk)
  change g.inner x ((1 / 2 : ℝ) • ((eb • B x + w x • db) + (ek • K x + w x • dk)))
    ((1 / 2 : ℝ) • ((eb • B x + w x • db) + (ek • K x + w x • dk))) ≤ _
  rw [g.metric_inner_smul_self]
  nlinarith only [hb, hk, hbk, hb1, hk1, hb2, hk2]
end DifferentialGeometry.Geometry.Operator
