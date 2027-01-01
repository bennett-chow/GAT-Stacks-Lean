/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.WeightedDivergenceSmooth
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds

/-!
# The actual paired Hessian correction

The covariant formula defines a smooth tangent section for smooth data
and a nowhere-zero smooth weight. Its pointwise energy is controlled by
six scalar or connection energies, with explicit constants.
-/

noncomputable section
open Bundle
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
/-- The paired Hessian correction defined by the actual covariant formula is a smooth section. -/
theorem contMDiff_pairedHessianCorrection
    (g : SmoothRiemannianMetric I M) {m : M → ℝ}
    (hm : ContMDiff I 𝓘(ℝ) ∞ m) (hm0 : ∀ x, m x ≠ 0)
    (w : C^∞⟮I, M; ℝ⟯)
    (B K : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x => TotalSpace.mk' E x ((1 / 2 : ℝ) •
        (((mvfderiv I w x (B x) + w x * weightedDivergence g m B x) • B x +
          w x • ((LeviCivita g).toFun B x (B x))) +
         ((mvfderiv I w x (K x) + w x * weightedDivergence g m K x) • K x +
          w x • ((LeviCivita g).toFun K x (K x)))))) := by
  have hconn (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
        (fun x => TotalSpace.mk' (E →L[ℝ] E) x ((LeviCivita g).toFun V x)) := by
    rw [← contMDiffOn_univ]
    apply LeviCivita_section_contMDiffOn_univ g
    simpa only [ENat.coe_top_add_one] using V.contMDiff.contMDiffOn
  let DB : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨fun x => (LeviCivita g).toFun B x (B x), (hconn B).clm_bundle_apply B.contMDiff⟩
  let DK : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨fun x => (LeviCivita g).toFun K x (K x), (hconn K).clm_bundle_apply K.contMDiff⟩
  let cb : C^∞⟮I, M; ℝ⟯ :=
    ⟨fun x => mvfderiv I w x (B x) + w x * weightedDivergence g m B x,
      (contMDiff_directionalDerivative w.contMDiff B).add
        (w.contMDiff.mul (contMDiff_weightedDivergence g hm hm0 B))⟩
  let ck : C^∞⟮I, M; ℝ⟯ :=
    ⟨fun x => mvfderiv I w x (K x) + w x * weightedDivergence g m K x,
      (contMDiff_directionalDerivative w.contMDiff K).add
        (w.contMDiff.mul (contMDiff_weightedDivergence g hm hm0 K))⟩
  exact ((1 / 2 : ℝ) •
    ((multiplySmoothVectorField cb B + multiplySmoothVectorField w DB) +
      (multiplySmoothVectorField ck K + multiplySmoothVectorField w DK))).contMDiff
end DifferentialGeometry.Geometry.Operator

noncomputable section
open Bundle
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
/-- Profile, score and covariant derivative energies control the correction pointwise. -/
theorem metric_energy_pairedHessianCorrection_le
    (g : SmoothRiemannianMetric I M) (m w : M → ℝ)
    (B K : (x : M) → TangentSpace I x) (x : M) {W A : ℝ}
    (hw : |w x| ≤ W)
    (hB : g.inner x (B x) (B x) ≤ A ^ 2)
    (hK : g.inner x (K x) (K x) ≤ A ^ 2) :
    let Q := (1 / 2 : ℝ) •
        (((mvfderiv I w x (B x) + w x * weightedDivergence g m B x) • B x +
          w x • ((LeviCivita g).toFun B x (B x))) +
         ((mvfderiv I w x (K x) + w x * weightedDivergence g m K x) • K x +
          w x • ((LeviCivita g).toFun K x (K x))))
    g.inner x Q Q ≤
      2 * A ^ 2 * ((mvfderiv I w x (B x)) ^ 2 + (mvfderiv I w x (K x)) ^ 2) +
      2 * A ^ 2 * W ^ 2 * ((weightedDivergence g m B x) ^ 2 +
        (weightedDivergence g m K x) ^ 2) +
      W ^ 2 * (g.inner x ((LeviCivita g).toFun B x (B x))
          ((LeviCivita g).toFun B x (B x)) +
        g.inner x ((LeviCivita g).toFun K x (K x))
          ((LeviCivita g).toFun K x (K x))) := by
  let db := (LeviCivita g).toFun B x (B x)
  let dk := (LeviCivita g).toFun K x (K x)
  let cb := mvfderiv I w x (B x) + w x * weightedDivergence g m B x
  let ck := mvfderiv I w x (K x) + w x * weightedDivergence g m K x
  let tb := cb • B x + w x • db
  let tk := ck • K x + w x • dk
  have hsum (v z : TangentSpace I x) :
      g.inner x (v + z) (v + z) ≤ 2 * (g.inner x v v + g.inner x z z) := by
    have hn := metric_inner_self_nonneg g x (v - z)
    have hid : g.inner x (v + z) (v + z) + g.inner x (v - z) (v - z) =
        2 * (g.inner x v v + g.inner x z z) := by
      simp only [map_add, add_apply, map_sub, sub_apply]
      ring
    linarith
  have htb := hsum (cb • B x) (w x • db)
  have htk := hsum (ck • K x) (w x • dk)
  rw [g.metric_inner_smul_self, g.metric_inner_smul_self] at htb htk
  have hW : 0 ≤ W := (abs_nonneg (w x)).trans hw
  have hw2 : w x ^ 2 ≤ W ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (w x)) hW).2 hw
  have hcb : cb ^ 2 ≤ 2 * ((mvfderiv I w x (B x)) ^ 2 +
      W ^ 2 * (weightedDivergence g m B x) ^ 2) := by
    have ha : cb ^ 2 ≤ 2 * ((mvfderiv I w x (B x)) ^ 2 +
        (w x * weightedDivergence g m B x) ^ 2) := add_sq_le
    have hb := mul_le_mul_of_nonneg_right hw2 (sq_nonneg (weightedDivergence g m B x))
    nlinarith only [ha, hb]
  have hck : ck ^ 2 ≤ 2 * ((mvfderiv I w x (K x)) ^ 2 +
      W ^ 2 * (weightedDivergence g m K x) ^ 2) := by
    have ha : ck ^ 2 ≤ 2 * ((mvfderiv I w x (K x)) ^ 2 +
        (w x * weightedDivergence g m K x) ^ 2) := add_sq_le
    have hb := mul_le_mul_of_nonneg_right hw2 (sq_nonneg (weightedDivergence g m K x))
    nlinarith only [ha, hb]
  have hb1 := mul_le_mul_of_nonneg_left hB (sq_nonneg cb)
  have hk1 := mul_le_mul_of_nonneg_left hK (sq_nonneg ck)
  have hb2 := mul_le_mul_of_nonneg_left hcb (sq_nonneg A)
  have hk2 := mul_le_mul_of_nonneg_left hck (sq_nonneg A)
  have hb3 := mul_le_mul_of_nonneg_right hw2 (metric_inner_self_nonneg g x db)
  have hk3 := mul_le_mul_of_nonneg_right hw2 (metric_inner_self_nonneg g x dk)
  have ht := hsum tb tk
  change g.inner x ((1 / 2 : ℝ) • (tb + tk)) ((1 / 2 : ℝ) • (tb + tk)) ≤ _
  rw [g.metric_inner_smul_self]
  change g.inner x tb tb ≤ _ at htb
  change g.inner x tk tk ≤ _ at htk
  nlinarith only [ht, htb, htk, hb1, hk1, hb2, hk2, hb3, hk3]
end DifferentialGeometry.Geometry.Operator

