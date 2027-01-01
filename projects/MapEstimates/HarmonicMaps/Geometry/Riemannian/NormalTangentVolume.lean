/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.FramedExponentialNormBounds
import HarmonicMaps.Analysis.FiniteDimensional.NormDetBounds
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Actual tangent-volume comparison in normal coordinates

Both input and output metric factors are measured using the actual exponential
differentials and orthonormal target frames. The SAME input k-plane is retained;
the exponent is its dimension, not the ambient dimension. A relative norm-
determinant comparison supplies the volume factor without a new spectral proof.
This is a pointwise tangent statement, not an integrated family-mass theorem.
Source: Chow--Jiang--Naber, Chapter6, normal_tangent_volume, V183.
-/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal InnerProductSpace
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential Variation VolumeComparison CovariantDerivativeAlong
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Transport of the actual tangent k-volume includes both normal-coordinate
metric errors. The linear update and the input plane are retained literally. -/
theorem framedExpMap_tangent_normDet_bounds
    (g : SmoothRiemannianMetric I M) (p : M) {K R : ℝ}
    (hinj : InjOn (framedExpMap g p) (Metric.ball (0 : E) R))
    (hsmall : K ^ 2 * R ^ 2 ≤ 1 / 2)
    (hsec : ∀ q ∈ riemannianBallOf g p R, ∀ v w : TangentSpace I q,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g q v w| ≤ K ^ 2)
    (z w : E) (hz : z ∈ Metric.ball (0 : E) R) (hw : w ∈ Metric.ball (0 : E) R)
    (P : Submodule ℝ E) (D : E →L[ℝ] E) {q : ℝ} (hq₀ : 0 ≤ q) (hq : q ≤ 1)
    (hD : ∀ v : P, |‖D v‖ - ‖(v : E)‖| ≤ q * ‖(v : E)‖) :
    let δ := (2 / 5 : ℝ) * (K ^ 2 * R ^ 2)
    let Q : E → E →ₗ[ℝ] E := fun x =>
      (normalFrame g (framedExpMap g p x)).symm.toLinearMap.comp
        (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) x).toLinearMap
    let A := (Q z).comp P.subtype
    let B := (Q w).comp (D.toLinearMap.comp P.subtype)
    0 < A.normDet ∧
      (((1 - δ) * (1 - q)) / (1 + δ)) ^ Module.finrank ℝ P * A.normDet ≤ B.normDet ∧
      B.normDet ≤ (((1 + δ) * (1 + q)) / (1 - δ)) ^ Module.finrank ℝ P * A.normDet := by
  classical
  let δ := (2 / 5 : ℝ) * (K ^ 2 * R ^ 2)
  let Q : E → E →ₗ[ℝ] E := fun x =>
    (normalFrame g (framedExpMap g p x)).symm.toLinearMap.comp
      (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) x).toLinearMap
  let A := (Q z).comp P.subtype
  let B := (Q w).comp (D.toLinearMap.comp P.subtype)
  have hδ₀ : 0 ≤ δ := by dsimp [δ]; positivity
  have hδ : δ ≤ 1 / 5 := by dsimp [δ]; linarith
  have hm : 0 < 1 - δ := by linarith
  have hp : 0 < 1 + δ := by positivity
  have hmetric (x : E) (hx : x ∈ Metric.ball (0 : E) R) (v : E) :
      (1 - δ) * ‖v‖ ≤ ‖Q x v‖ ∧ ‖Q x v‖ ≤ (1 + δ) * ‖v‖ := by
    have hxn : ‖x‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hx
    have hR : 0 < R := (norm_nonneg x).trans_lt hxn
    have hsq : ‖x‖ ^ 2 ≤ R ^ 2 := (sq_le_sq₀ (norm_nonneg _) hR.le).mpr hxn.le
    have hd : (2 / 5 : ℝ) * (K ^ 2 * ‖x‖ ^ 2) ≤ δ := by
      dsimp [δ]
      gcongr
    have hn : ‖Q x v‖ = Real.sqrt (g.inner (framedExpMap g p x)
        (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) x v)
        (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) x v)) := by
      rw [← normalFrame_sqrt g (framedExpMap g p x) (Q x v)]
      change Real.sqrt (g.inner (framedExpMap g p x)
        (normalFrame g (framedExpMap g p x) ((normalFrame g (framedExpMap g p x)).symm _))
        (normalFrame g (framedExpMap g p x) ((normalFrame g (framedExpMap g p x)).symm _))) = _
      rw [ContinuousLinearEquiv.apply_symm_apply]
      rfl
    have hb := mfderiv_framedExpMap_norm_bounds_of_sectional_bound
      g p hinj hsmall hsec x hx v
    rw [hn]
    constructor
    · exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hd 1) (norm_nonneg v)).trans hb.1
    · exact hb.2.trans (mul_le_mul_of_nonneg_right (add_le_add (le_refl 1) hd) (norm_nonneg v))
  have hAlo (v : P) : (1 - δ) * ‖v‖ ≤ ‖A v‖ := (hmetric z hz v).1
  have hAhi (v : P) : ‖A v‖ ≤ (1 + δ) * ‖v‖ := (hmetric z hz v).2
  have hAi : Function.Injective A := by
    intro v t hvt
    have he := hAlo (v - t)
    rw [map_sub, hvt, sub_self, norm_zero] at he
    have hn : ‖v - t‖ = 0 := le_antisymm (by nlinarith)
      (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp hn)
  have hApos : 0 < A.normDet := lt_of_le_of_ne A.normDet_nonneg
    (Ne.symm ((A.normDet_ne_zero_tfae.out 5 1).mp hAi))
  let α := ((1 - δ) * (1 - q)) / (1 + δ)
  let β := ((1 + δ) * (1 + q)) / (1 - δ)
  have hα : 0 ≤ α := div_nonneg (mul_nonneg hm.le (sub_nonneg.mpr hq)) hp.le
  have hβ : 0 ≤ β := div_nonneg (mul_nonneg hp.le (by linarith)) hm.le
  have hlo (v : P) : α * ‖A v‖ ≤ ‖B v‖ := by
    have hcoord : (1 - q) * ‖(v : E)‖ ≤ ‖D v‖ := by
      have h := (abs_le.mp (hD v)).1
      nlinarith
    calc
      α * ‖A v‖ ≤ α * ((1 + δ) * ‖v‖) := mul_le_mul_of_nonneg_left (hAhi v) hα
      _ = (1 - δ) * ((1 - q) * ‖v‖) := by dsimp [α]; field_simp
      _ ≤ (1 - δ) * ‖D v‖ := mul_le_mul_of_nonneg_left hcoord hm.le
      _ ≤ ‖B v‖ := (hmetric w hw (D v)).1
  have hhi (v : P) : ‖B v‖ ≤ β * ‖A v‖ := by
    have hcoord : ‖D v‖ ≤ (1 + q) * ‖(v : E)‖ := by
      have h := (abs_le.mp (hD v)).2
      nlinarith
    calc
      ‖B v‖ ≤ (1 + δ) * ‖D v‖ := (hmetric w hw (D v)).2
      _ ≤ (1 + δ) * ((1 + q) * ‖v‖) := mul_le_mul_of_nonneg_left hcoord hp.le
      _ = β * ((1 - δ) * ‖v‖) := by dsimp [β]; field_simp
      _ ≤ β * ‖A v‖ := mul_le_mul_of_nonneg_left (hAlo v) hβ
  exact ⟨hApos, A.normDet_bounds_of_relative_norm_bounds B hα hlo hhi⟩

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end
