/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Basic
import HarmonicMaps.Geometry.Riemannian.FramedExponentialParallel

/-!
# Two-sided metric bounds for the actual exponential differential

The already proved comparison with radial parallel transport gives both norm
bounds. The transport is chosen separately for each vector; its metric norm
is constant along the original geodesic. No coherent frame choice is needed.
-/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential Variation VolumeComparison CovariantDerivativeAlong
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The exponential differential has two-sided metric norm distortion with
coefficient two fifths on the original sectional-curvature window. -/
theorem mfderiv_framedExpMap_norm_bounds_of_sectional_bound
    (g : SmoothRiemannianMetric I M) (p : M) {K R : ℝ}
    (hinj : InjOn (framedExpMap g p) (Metric.ball (0 : E) R))
    (hsmall : K ^ 2 * R ^ 2 ≤ 1 / 2)
    (hsec : ∀ q ∈ riemannianBallOf g p R, ∀ v w : TangentSpace I q,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g q v w| ≤ K ^ 2)
    (z : E) (hz : z ∈ Metric.ball (0 : E) R) (w : E) :
    let δ := (2 / 5 : ℝ) * (K ^ 2 * ‖z‖ ^ 2)
    let D := mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z w
    (1 - δ) * ‖w‖ ≤ Real.sqrt (g.inner (framedExpMap g p z) D D) ∧
      Real.sqrt (g.inner (framedExpMap g p z) D D) ≤ (1 + δ) * ‖w‖ := by
  obtain ⟨P, hP0, hPdiff, hPpar, herr⟩ :=
    exists_parallel_framedExpMap_comparison_of_sectional_bound g p hinj hsmall hsec z hz w
  let γ := radialCurve (I := I) g p (normalFrame g p z)
  have hzdom := exp_dom_of_inj g p hinj hz
  have hγ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ContMDiffAt 𝓘(ℝ, ℝ) I 1 γ t := by
    exact ((contMDiffAt_expMap (I := I) g p (smul_mem_expDomain hzdom ht)).comp t
      (contMDiff_id.smul contMDiff_const).contMDiffAt).of_le (by norm_num)
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun s => g.inner (γ s) (P s) (P s)) 0 t := by
    have hpt : covDerivAlong (I := I) g γ P t = 0 := hPpar t ht
    simpa only [hpt, map_zero] using
      parInner_deriv (I := I) le_rfl g γ P P t (hγ t ht)
        (hPdiff t ht) (hPdiff t ht) (hPpar t ht)
  have hc := constant_of_has_deriv_right_zero
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (Set.mem_Icc_of_Ico ht)).hasDerivWithinAt)
    1 (right_mem_Icc.mpr zero_le_one)
  let q := framedExpMap g p z
  let D := mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z w
  let Q : TangentSpace I q := show E from P 1
  have hQ : Real.sqrt (g.inner q Q Q) = ‖w‖ := by
    have hs := congrArg Real.sqrt hc
    let G : M → E → E → ℝ := fun a v w => g.inner a v w
    change Real.sqrt (G (γ 1) (P 1) (P 1)) =
      Real.sqrt (G (γ 0) (P 0) (P 0)) at hs
    have h1 : γ 1 = q := VolumeComparison.radialCurve_one g p _
    have h0 : γ 0 = p := VolumeComparison.radialCurve_zero g p _
    rw [h1, h0, hP0] at hs
    simpa only [G, normalFrame_normSq, Real.sqrt_sq (norm_nonneg w)] using hs
  have hb : Real.sqrt (g.inner q (D - Q) (D - Q)) ≤
      (2 / 5 : ℝ) * (K ^ 2 * ‖z‖ ^ 2) * ‖w‖ := herr
  have hup := sqrt_inner_add_le g q (D - Q) Q
  rw [sub_add_cancel, hQ] at hup
  have hlo := sqrt_inner_add_le g q (-(D - Q)) D
  have hcancel : -(D - Q) + D = Q := by abel
  rw [hcancel, hQ] at hlo
  simp only [map_neg, neg_apply, neg_neg] at hlo
  dsimp only
  constructor <;> nlinarith

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end

noncomputable section

open Bundle Filter Manifold Set DifferentialGeometry Metric
open scoped Manifold ContDiff Topology ENNReal NNReal BigOperators

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

open Exponential Variation VolumeComparison CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The actual retained normal chart has two-sided original-metric differential
bounds on its twelve-scale ball, with the exact uniform error at most 1/10240.
Injectivity is inherited from the supplied full chart, and curvature remains
on the original ball of radius two. -/
theorem retained_normal_chart_metric_bounds_on_twelve_ball
    (g : SmoothRiemannianMetric I M) (p : M) {K ι s : ℝ}
    (hK : 0 ≤ K) (hs : 0 < s)
    (hsρ : 48 * s ≤ min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K))))
    (hsec : ∀ x ∈ riemannianBallOf g p 2, ∀ v w : TangentSpace I x,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g x v w| ≤ K ^ 2)
    (b : M) (hb : b ∈ riemannianBallOf g p (3 / 4))
    (Fb : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    (hsrc : Fb.source = ball (0 : E)
      (2 * min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))))
    (hFb : Fb.toFun = framedExpMap g b) :
    let δ := (2 / 5 : ℝ) * (K ^ 2 * (12 * s) ^ 2)
    0 ≤ δ ∧ δ ≤ 1 / 10240 ∧
      ∀ w ∈ ball (0 : E) (12 * s), ∀ v : E,
        (1 - δ) * ‖v‖ ≤
          Real.sqrt (g.inner (Fb w) (mfderiv 𝓘(ℝ, E) I Fb w v)
            (mfderiv 𝓘(ℝ, E) I Fb w v)) ∧
        Real.sqrt (g.inner (Fb w) (mfderiv 𝓘(ℝ, E) I Fb w v)
          (mfderiv 𝓘(ℝ, E) I Fb w v)) ≤ (1 + δ) * ‖v‖ := by
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  change 48 * s ≤ ρ at hsρ
  change Fb.source = ball (0 : E) (2 * ρ) at hsrc
  have hH : 0 < max (1 : ℝ) K := lt_max_of_lt_left zero_lt_one
  have hρ : 0 < ρ := lt_of_lt_of_le (by positivity : 0 < 48 * s) hsρ
  have hρ1 : ρ ≤ 1 / 16 := min_le_left _ _
  have hρK : ρ ≤ 1 / (16 * max 1 K) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hKρ : K * ρ ≤ 1 / 16 := by
    have hm := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 16) hH)).mp hρK
    have hc := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) K) hρ.le
    nlinarith
  have hs12 : 12 * s ≤ ρ / 4 := by linarith
  have hinj₂ : InjOn (framedExpMap g b) (ball (0 : E) (2 * ρ)) := by
    rw [← hsrc, ← hFb]
    exact Fb.injOn
  have hinj12 : InjOn (framedExpMap g b) (ball (0 : E) (12 * s)) :=
    hinj₂.mono (ball_subset_ball (by linarith : 12 * s ≤ 2 * ρ))
  have hK12 : K * (12 * s) ≤ 1 / 64 := by
    have hm := mul_le_mul_of_nonneg_left hs12 hK
    nlinarith
  have hsquare : K ^ 2 * (12 * s) ^ 2 ≤ 1 / 4096 := by
    have hsq := (sq_le_sq₀ (mul_nonneg hK (by positivity : 0 ≤ 12 * s))
      (by norm_num : (0 : ℝ) ≤ 1 / 64)).mpr hK12
    nlinarith
  have hsmall : K ^ 2 * (12 * s) ^ 2 ≤ 1 / 2 := by linarith
  have hsec12 : ∀ x ∈ riemannianBallOf g b (12 * s), ∀ v w : TangentSpace I x,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g x v w| ≤ K ^ 2 := by
    intro x hx v w hvw
    apply hsec x ?_ v w hvw
    calc riemannianEDistOf g p x
        ≤ riemannianEDistOf g p b + riemannianEDistOf g b x :=
          riemannianEDistOf_triangle g p b x
      _ ≤ ENNReal.ofReal (3 / 4 : ℝ) + ENNReal.ofReal (12 * s) := add_le_add hb.le hx.le
      _ = ENNReal.ofReal (3 / 4 + 12 * s) :=
        (ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 3 / 4) (by positivity)).symm
      _ < ENNReal.ofReal (2 : ℝ) :=
        (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 2)).mpr (by linarith)
  dsimp only
  refine ⟨by positivity, by linarith, ?_⟩
  intro w hw v
  have hwn : ‖w‖ < 12 * s := by simpa only [mem_ball, dist_zero_right] using hw
  have hsq : ‖w‖ ^ 2 ≤ (12 * s) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hwn.le
  have hd : (2 / 5 : ℝ) * (K ^ 2 * ‖w‖ ^ 2) ≤
      (2 / 5 : ℝ) * (K ^ 2 * (12 * s) ^ 2) := by gcongr
  have hbound := mfderiv_framedExpMap_norm_bounds_of_sectional_bound
    g b hinj12 hsmall hsec12 w hw v
  dsimp only at hbound
  change (Fb : E → M) = framedExpMap g b at hFb
  rw [← hFb] at hbound
  exact ⟨(mul_le_mul_of_nonneg_right (sub_le_sub_left hd 1) (norm_nonneg v)).trans hbound.1,
    hbound.2.trans (mul_le_mul_of_nonneg_right (add_le_add (le_refl 1) hd) (norm_nonneg v))⟩

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end
