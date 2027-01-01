/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.NormalExponentialCurvature
import HarmonicMaps.Geometry.Riemannian.FramedExponentialRadial
import HarmonicMaps.Geometry.Riemannian.ExponentialDistance
import DifferentialGeometry.Geometry.Exponential.GaussLemma.Pullback
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import HarmonicMaps.Geometry.Riemannian.GradientDifferenceAlong
import HarmonicMaps.Geometry.Riemannian.LocalParallelTransport
import HarmonicMaps.Geometry.Riemannian.FramedCompactBallHessian
import HarmonicMaps.Geometry.Riemannian.FramedSquaredDistanceEndpoint
import HarmonicMaps.Geometry.Riemannian.RadialCurveLocal

/-! # Local moving centers for the actual squared-distance gradients

The two compact normal balls supply the potentials, Hessian bounds, and
identification of the supplied inverse-exponential initial vector.
No completeness or connectedness of the source is assumed. Finite distances
are derived from the actual supplied exponential vectors, not from totalized
real distance inequalities.
-/
noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open NormalCoordinates DifferentialGeometry.Geometry.Curvature
open Variation VolumeComparison CovariantDerivativeAlong

private theorem integral_local_two_center_quadratic (K d ℓ : ℝ) :
    (∫ t in (0 : ℝ)..1, (K ^ 2 * (t * ℓ) ^ 2 + K ^ 2 * (d + t * ℓ) ^ 2) * ℓ) =
      K ^ 2 * (d ^ 2 * ℓ + d * ℓ ^ 2 + (2 / 3 : ℝ) * ℓ ^ 3) := by
  have heq : (fun t : ℝ => (K ^ 2 * (t * ℓ) ^ 2 + K ^ 2 * (d + t * ℓ) ^ 2) * ℓ) =
      fun t => K ^ 2 * d ^ 2 * ℓ + (2 * K ^ 2 * d * ℓ ^ 2) * t +
        (2 * K ^ 2 * ℓ ^ 3) * t ^ 2 := by funext t; ring
  rw [heq, intervalIntegral.integral_add, intervalIntegral.integral_add]
  · rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_id,
      integral_pow]
    norm_num
    ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The actual two-center gradient error along a radial geodesic is bounded
by the integral of the two quadratic Hessian errors, with the exact constants. -/
theorem squaredDistance_grad_difference_sub_parallel_le_of_framed_normal_balls
    (g : SmoothRiemannianMetric I M) (x y : M) {K R : ℝ} (hR : 0 < R)
    (hcompactx : IsCompact (riemannianClosedBallOf g x R))
    (hcompacty : IsCompact (riemannianClosedBallOf g y R))
    (hsmall : K ^ 2 * R ^ 2 < (Real.pi / 2) ^ 2)
    (hinjx : InjOn (framedExpMap g x) (Metric.ball (0 : E) R))
    (hinjy : InjOn (framedExpMap g y) (Metric.ball (0 : E) R))
    (hsecx : ∀ z ∈ riemannianBallOf g x R, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2)
    (hsecy : ∀ z ∈ riemannianBallOf g y R, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2)
    (u v : TangentSpace I x) (hu : Real.sqrt (g.inner x u u) < R)
    (huy : expMap g x u = y) (hv : v ∈ expDomain g x)
    (hwindow : (riemannianEDistOf g x y).toReal + Real.sqrt (g.inner x v v) < R)
    (P : ∀ t : ℝ, TangentSpace I (radialCurve (I := I) g x (v : E) t))
    (hPdiff : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ
      (chartRepAt (I := I) (radialCurve (I := I) g x (v : E)) P t) t)
    (hPpar : ∀ t ∈ Icc (0 : ℝ) 1,
      covDerivAlong (I := I) g (radialCurve (I := I) g x (v : E)) P t = 0)
    (hP0 : (P 0 : E) = u) :
    let q := expMap g x v
    let Yx := gradFun g (fun z => (1 / 2 : ℝ) * (riemannianEDistOf g x z).toReal ^ 2) q
    let Yy := gradFun g (fun z => (1 / 2 : ℝ) * (riemannianEDistOf g y z).toReal ^ 2) q
    let Q : TangentSpace I q := show E from P 1
    let Z : TangentSpace I q := Yx - Yy - Q
    let d := (riemannianEDistOf g x y).toReal
    let ℓ := Real.sqrt (g.inner x v v)
    Real.sqrt (g.inner q Z Z) ≤ K ^ 2 * (d ^ 2 * ℓ + d * ℓ ^ 2 + (2 / 3 : ℝ) * ℓ ^ 3) := by
  have hix := (injOn_framedExpMap_iff g x R).mp hinjx
  have hlocx := isLocalDiffeomorphOn_framedExpMap_of_sectional_bound
    g x hinjx hsmall hsecx
  have hlocy := isLocalDiffeomorphOn_framedExpMap_of_sectional_bound
    g y hinjy hsmall hsecy
  have hudom : u ∈ expDomain g x := by
    obtain ⟨a, rfl⟩ := (normalFrame g x).surjective u
    exact exp_dom_of_inj g x hinjx (by
      simpa only [Metric.mem_ball, dist_zero_right, normalFrame_sqrt] using hu)
  have hxyfin : riemannianEDistOf g x y ≠ ⊤ := by
    rw [← huy]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (riemannianEDistOf_expMap_le g x hudom)
  have hyxfin : riemannianEDistOf g y x ≠ ⊤ := by
    rw [riemannianEDistOf_comm g y x]
    exact hxyfin
  let d := (riemannianEDistOf g x y).toReal
  let ℓ := Real.sqrt (g.inner x v v)
  have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
  have hℓ0 : 0 ≤ ℓ := Real.sqrt_nonneg _
  let γ := radialCurve (I := I) g x (v : E)
  let T : Set ℝ := {t | (show TangentSpace I x from t • (v : E)) ∈ expDomain g x}
  have hT : IsOpen T := (isOpen_expDomain g x).preimage
    (continuous_id.smul (continuous_const : Continuous (fun _ : ℝ => (v : E))))
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) I (2 : ℕ∞) γ T := by
    intro t ht
    exact ((contMDiffAt_expMap (I := I) g x ht).comp t
      (contMDiff_id.smul contMDiff_const).contMDiffAt).contMDiffWithinAt.of_le
        (by decide : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  have hseg : Icc (0 : ℝ) 1 ⊆ T := fun t ht => smul_mem_expDomain hv ht
  have hxfin t (ht : t ∈ Icc (0 : ℝ) 1) : riemannianEDistOf g x (γ t) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (riemannianEDistOf_expMap_le g x (smul_mem_expDomain hv ht))
  have hyfin t (ht : t ∈ Icc (0 : ℝ) 1) : riemannianEDistOf g y (γ t) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hyxfin, hxfin t ht⟩)
      (riemannianEDistOf_triangle g y x (γ t))
  have hdx t (ht : t ∈ Icc (0 : ℝ) 1) : (riemannianEDistOf g x (γ t)).toReal ≤ t * ℓ := by
    have h := riemannianEDistOf_expMap_le g x (smul_mem_expDomain hv ht)
    rw [sqrt_inner_smul, abs_of_nonneg ht.1] at h
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg ht.1 hℓ0))
  have hdy t (ht : t ∈ Icc (0 : ℝ) 1) : (riemannianEDistOf g y (γ t)).toReal ≤ d + t * ℓ := by
    have h := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨hyxfin, hxfin t ht⟩)
      (riemannianEDistOf_triangle g y x (γ t))
    rw [ENNReal.toReal_add (hyxfin)
      (hxfin t ht), riemannianEDistOf_comm g y x] at h
    exact h.trans (add_le_add_right (hdx t ht) d)
  have hmem (p q : M) (hfin : riemannianEDistOf g p q ≠ ⊤)
      (h : (riemannianEDistOf g p q).toReal < R) : q ∈ riemannianBallOf g p R := by
    apply (ENNReal.toReal_lt_toReal (hfin) ENNReal.ofReal_ne_top).mp
    rwa [ENNReal.toReal_ofReal hR.le]
  have hγx : MapsTo γ (Icc (0 : ℝ) 1) (riemannianBallOf g x R) := by
    intro t ht
    apply hmem x (γ t) (hxfin t ht)
    have htℓ := mul_le_of_le_one_left hℓ0 ht.2
    exact (hdx t ht).trans_lt (by dsimp only [d, ℓ] at *; linarith)
  have hγy : MapsTo γ (Icc (0 : ℝ) 1) (riemannianBallOf g y R) := by
    intro t ht
    apply hmem y (γ t) (hyfin t ht)
    exact (hdy t ht).trans_lt
      ((add_le_add_right (mul_le_of_le_one_left hℓ0 ht.2) d).trans_lt hwindow)
  let f := fun z => (1 / 2 : ℝ) * (riemannianEDistOf g x z).toReal ^ 2
  let h := fun z => (1 / 2 : ℝ) * (riemannianEDistOf g y z).toReal ^ 2
  have hf := contMDiffOn_squaredDistance_of_framedExpMap g x hR hinjx hlocx
  have hh := contMDiffOn_squaredDistance_of_framedExpMap g y hR hinjy hlocy
  have hx : x ∈ riemannianBallOf g x R :=
    hmem x x (by rw [riemannianEDistOf_self]; exact ENNReal.zero_ne_top)
    (by simpa only [riemannianEDistOf_self, ENNReal.toReal_zero] using hR)
  have hyx : x ∈ riemannianBallOf g y R := hmem y x hyxfin (by
    rw [riemannianEDistOf_comm g y x]; dsimp only [d, ℓ] at *; linarith)
  have hfx : gradFun g f x = 0 := by
    have h := gradient_squaredDistance_eq_neg_of_framedExpMap_eq g x hR
      hinjx hlocx hx hix 0 (by simpa using hR) (expMap_zero g x)
    simpa only [neg_zero] using! h
  have hhx : gradFun g h x = -u := gradient_squaredDistance_eq_neg_of_framedExpMap_eq
    g y hR hinjy hlocy hyx hix u hu huy
  have hγ0 : γ 0 = x := radialCurve_zero g x (v : E)
  have hPinit : P 0 = gradFun g f (γ 0) - gradFun g h (γ 0) := by
    rw [hP0, hγ0, hfx, hhx]
    simp only [sub_neg_eq_add, zero_add]
    rfl
  have hspeed t (ht : t ∈ Icc (0 : ℝ) 1) :
      Real.sqrt (g.inner (γ t) (curveVelocity (I := I) γ t) (curveVelocity (I := I) γ t)) = ℓ := by
    exact congrArg Real.sqrt
      (inner_curveVelocity_expMap_smul g x (v : E) (smul_mem_expDomain hv ht))
  let C := fun t : ℝ => K ^ 2 * (t * ℓ) ^ 2
  let D := fun t : ℝ => K ^ 2 * (d + t * ℓ) ^ 2
  have hfb t (ht : t ∈ Icc (0 : ℝ) 1) (w : TangentSpace I (γ t)) :
      |hessFun g f (γ t) w w - g.inner (γ t) w w| ≤ C t * g.inner (γ t) w w := by
    apply (abs_squaredDistance_hess_sub_inner_le_of_framed_compact_ball g x
      hR hcompactx hsmall hinjx hsecx (hγx ht) w).trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((sq_le_sq₀ ENNReal.toReal_nonneg
        (mul_nonneg ht.1 hℓ0)).mpr (hdx t ht)) (sq_nonneg K))
      (metric_inner_self_nonneg g _ _)
  have hhb t (ht : t ∈ Icc (0 : ℝ) 1) (w : TangentSpace I (γ t)) :
      |hessFun g h (γ t) w w - g.inner (γ t) w w| ≤ D t * g.inner (γ t) w w := by
    apply (abs_squaredDistance_hess_sub_inner_le_of_framed_compact_ball g y
      hR hcompacty hsmall hinjy hsecy (hγy ht) w).trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((sq_le_sq₀ ENNReal.toReal_nonneg
        (add_nonneg hd0 (mul_nonneg ht.1 hℓ0))).mpr (hdy t ht)) (sq_nonneg K))
      (metric_inner_self_nonneg g _ _)
  have hA : IntervalIntegrable (fun t => (C t + D t) *
      Real.sqrt (g.inner (γ t) (curveVelocity (I := I) γ t)
        (curveVelocity (I := I) γ t))) volume 0 1 := by
    apply (intervalIntegrable_congr (g := fun t => (C t + D t) * ℓ) ?_).mpr
      (Continuous.intervalIntegrable (by dsimp only [C, D]; fun_prop) _ _)
    intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    dsimp only
    rw [hspeed t ⟨ht.1.le, ht.2⟩]
  have hb := norm_grad_difference_sub_parallel_le_integral g γ
    (isOpen_lt (continuous_riemannianEDist g x) continuous_const) hf
    (isOpen_lt (continuous_riemannianEDist g y) continuous_const) hh
    hγ hT zero_le_one hseg hγx hγy P hPdiff hPpar hPinit
    (fun t _ => mul_nonneg (sq_nonneg K) (sq_nonneg (t * ℓ)))
    (fun t _ => mul_nonneg (sq_nonneg K) (sq_nonneg (d + t * ℓ))) hfb hhb hA
  have hi : (∫ t in (0 : ℝ)..1, (C t + D t) *
      Real.sqrt (g.inner (γ t) (curveVelocity (I := I) γ t) (curveVelocity (I := I) γ t))) =
      K ^ 2 * (d ^ 2 * ℓ + d * ℓ ^ 2 + (2 / 3 : ℝ) * ℓ ^ 3) := by
    calc
      _ = ∫ t in (0 : ℝ)..1, (C t + D t) * ℓ := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le zero_le_one] at ht
        dsimp only
        rw [hspeed t ht]
      _ = _ := integral_local_two_center_quadratic K d ℓ
  rw [hi] at hb
  have hγ1 : γ 1 = expMap g x v := radialCurve_one g x (v : E)
  let F : M → E := fun z => gradFun g f z
  let G : M → E := fun z => gradFun g h z
  let Q : E := P 1
  let Z : M → E := fun z => F z - G z - Q
  have hb' : Real.sqrt (g.inner (γ 1) (Z (γ 1)) (Z (γ 1))) ≤
      K ^ 2 * (d ^ 2 * ℓ + d * ℓ ^ 2 + (2 / 3 : ℝ) * ℓ ^ 3) := hb
  rw [hγ1] at hb'
  exact hb'

end DifferentialGeometry.Geometry.Riemannian.Exponential
end

/-! # Endpoint moving-center estimates on compact normal balls

The two compact normal balls supply the potentials, Hessian bounds, and
inverse-exponential initial vector.
No completeness of the source is assumed.
-/
noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature Variation VolumeComparison CovariantDerivativeAlong

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The actual normal inverse and radial parallel field give the exact
moving-center bound for three points with finite original distances. -/
theorem exists_squaredDistance_grad_moving_center_comparison_of_framed_normal_balls
    (g : SmoothRiemannianMetric I M) (x y : M) {K R : ℝ} (hR : 0 < R)
    (hcompactx : IsCompact (riemannianClosedBallOf g x R))
    (hcompacty : IsCompact (riemannianClosedBallOf g y R))
    (hsmall : K ^ 2 * R ^ 2 < (Real.pi / 2) ^ 2)
    (hinjx : InjOn (framedExpMap g x) (Metric.ball (0 : E) R))
    (hinjy : InjOn (framedExpMap g y) (Metric.ball (0 : E) R))
    (hsecx : ∀ z ∈ riemannianBallOf g x R, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2)
    (hsecy : ∀ z ∈ riemannianBallOf g y R, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2)
    (q : M) {r : ℝ} (hwindow : 2 * r < R)
    (hxyfin : riemannianEDistOf g x y ≠ ⊤)
    (hxqfin : riemannianEDistOf g x q ≠ ⊤)
    (hxy : (riemannianEDistOf g x y).toReal ≤ r)
    (hxq : (riemannianEDistOf g x q).toReal ≤ r) :
    ∃ u v : TangentSpace I x,
      u ∈ expDomain g x ∧ expMap g x u = y ∧
      Real.sqrt (g.inner x u u) = (riemannianEDistOf g x y).toReal ∧
      v ∈ expDomain g x ∧ expMap g x v = q ∧
      Real.sqrt (g.inner x v v) = (riemannianEDistOf g x q).toReal ∧
      ∃ P : ∀ t : ℝ, TangentSpace I (radialCurve (I := I) g x (v : E) t),
        (P 0 : E) = u ∧
        (∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ
          (chartRepAt (I := I) (radialCurve (I := I) g x (v : E)) P t) t) ∧
        (∀ t ∈ Icc (0 : ℝ) 1,
          covDerivAlong (I := I) g (radialCurve (I := I) g x (v : E)) P t = 0) ∧
        (let Yx := gradFun g (fun z => (1 / 2 : ℝ) * (riemannianEDistOf g x z).toReal ^ 2) q
         let Yy := gradFun g (fun z => (1 / 2 : ℝ) * (riemannianEDistOf g y z).toReal ^ 2) q
         let Q : TangentSpace I q := show E from P 1
         let Z := Yx - Yy - Q
         let d := (riemannianEDistOf g x y).toReal
         let ℓ := (riemannianEDistOf g x q).toReal
         Real.sqrt (g.inner q Z Z) ≤
           K ^ 2 * (d ^ 2 * ℓ + d * ℓ ^ 2 + (2 / 3 : ℝ) * ℓ ^ 3) ∧
         Real.sqrt (g.inner q Z Z) ≤ (8 / 3 : ℝ) * K ^ 2 * r ^ 3) := by
  have hr : 0 ≤ r := ENNReal.toReal_nonneg.trans hxy
  have hrR : r < R := lt_of_le_of_lt (by linarith : r ≤ 2 * r) hwindow
  have hmem (z : M) (hfin : riemannianEDistOf g x z ≠ ⊤)
      (hz : (riemannianEDistOf g x z).toReal ≤ r) :
      z ∈ riemannianBallOf g x R := by
    apply (ENNReal.toReal_lt_toReal hfin
      ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal hR.le]
    exact hz.trans_lt hrR
  have hloc := isLocalDiffeomorphOn_framedExpMap_of_sectional_bound
    g x hinjx hsmall hsecx
  obtain ⟨Φ, hsrc, htgt, hΦ, hnorm⟩ :=
    exists_framedExpMap_partialDiffeomorph_on_ball g x hR hinjx hloc
  have hinverse (z : M) (hz : z ∈ riemannianBallOf g x R) :
      let w := normalFrame g x (Φ.symm z)
      w ∈ expDomain g x ∧ expMap g x w = z ∧
        Real.sqrt (g.inner x w w) = (riemannianEDistOf g x z).toReal := by
    have hzΦ : z ∈ Φ.target := htgt.symm ▸ hz
    have hw : Φ.symm z ∈ Metric.ball (0 : E) R := hsrc ▸ Φ.map_target hzΦ
    refine ⟨exp_dom_of_inj g x hinjx hw, ?_, ?_⟩
    · change framedExpMap g x (Φ.symm z) = z
      rw [← hΦ]
      exact Φ.right_inv hzΦ
    · exact (normalFrame_sqrt g x (Φ.symm z)).trans (hnorm z hz).1
  let u := normalFrame g x (Φ.symm y)
  let v := normalFrame g x (Φ.symm q)
  obtain ⟨hudom, huy, hulen⟩ := hinverse y (hmem y hxyfin hxy)
  obtain ⟨hvdom, hvq, hvlen⟩ := hinverse q (hmem q hxqfin hxq)
  let γ := radialCurve (I := I) g x (v : E)
  let T : Set ℝ := {t | (show TangentSpace I x from t • (v : E)) ∈ expDomain g x}
  have hT : IsOpen T := (isOpen_expDomain g x).preimage
    (continuous_id.smul (continuous_const : Continuous (fun _ : ℝ => (v : E))))
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) I (2 : ℕ∞) γ T := by
    intro t ht
    exact ((contMDiffAt_expMap (I := I) g x ht).comp t
      (contMDiff_id.smul contMDiff_const).contMDiffAt).contMDiffWithinAt.of_le
        (by decide : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  obtain ⟨P, hP0, hPdiff, hPpar⟩ := exists_parallel_transport_on_Icc_of_contMDiffOn
    g γ hγ hT zero_le_one (fun t ht => smul_mem_expDomain hvdom ht)
    (show TangentSpace I (γ 0) from (u : E))
  have hsum : (riemannianEDistOf g x y).toReal + Real.sqrt (g.inner x v v) < R := by
    rw [hvlen]
    exact (add_le_add hxy hxq).trans_lt (by linarith)
  have hb := squaredDistance_grad_difference_sub_parallel_le_of_framed_normal_balls
    g x y hR hcompactx hcompacty
    hsmall hinjx hinjy hsecx hsecy u v (hulen.trans_lt (hxy.trans_lt hrR))
    huy hvdom hsum P hPdiff hPpar hP0
  let F : M → E := fun z => gradFun g
    (fun w => (1 / 2 : ℝ) * (riemannianEDistOf g x w).toReal ^ 2) z
  let G : M → E := fun z => gradFun g
    (fun w => (1 / 2 : ℝ) * (riemannianEDistOf g y w).toReal ^ 2) z
  let Q : E := P 1
  let Z : M → E := fun z => F z - G z - Q
  let d := (riemannianEDistOf g x y).toReal
  let ℓ := (riemannianEDistOf g x q).toReal
  have hb' : Real.sqrt (g.inner (expMap g x v) (Z (expMap g x v)) (Z (expMap g x v))) ≤
      K ^ 2 * (d ^ 2 * Real.sqrt (g.inner x v v) +
        d * Real.sqrt (g.inner x v v) ^ 2 + (2 / 3 : ℝ) * Real.sqrt (g.inner x v v) ^ 3) := hb
  rw [hvq, hvlen] at hb'
  refine ⟨u, v, hudom, huy, hulen, hvdom, hvq, hvlen, P, hP0, hPdiff, hPpar, hb', ?_⟩
  apply hb'.trans
  have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
  have hℓ0 : 0 ≤ ℓ := ENNReal.toReal_nonneg
  have hd2 : d ^ 2 ≤ r ^ 2 := (sq_le_sq₀ hd0 hr).mpr hxy
  have hℓ2 : ℓ ^ 2 ≤ r ^ 2 := (sq_le_sq₀ hℓ0 hr).mpr hxq
  have h1 : d ^ 2 * ℓ ≤ r ^ 3 := by
    calc
      _ ≤ r ^ 2 * r := mul_le_mul hd2 hxq hℓ0 (sq_nonneg r)
      _ = _ := by ring
  have h2 : d * ℓ ^ 2 ≤ r ^ 3 := by
    calc
      _ ≤ r * r ^ 2 := mul_le_mul hxy hℓ2 (sq_nonneg ℓ) hr
      _ = _ := by ring
  have h3 : ℓ ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ hℓ0 hxq 3
  have hs : d ^ 2 * ℓ + d * ℓ ^ 2 + (2 / 3 : ℝ) * ℓ ^ 3 ≤ (8 / 3 : ℝ) * r ^ 3 := by
    linarith
  exact (mul_le_mul_of_nonneg_left hs (sq_nonneg K)).trans_eq (by ring)

end DifferentialGeometry.Geometry.Riemannian.Exponential
end

/-! # Two squared-distance gradients along a short local curve

The original sectional and injectivity bounds supply both smooth potentials.
The error uses the actual distances to their centers and the metric speed.
-/
noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential Variation CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- On compact original-source normal balls, the transported difference
of two squared-distance gradients has error bounded by curvature times the
squared distance bounds, speed bound and parameter length. -/
theorem squaredDistance_grad_difference_sub_parallel_le_of_framed_normal_balls_along_curve
    (g : SmoothRiemannianMetric I M) (x y : M) {K R : ℝ} (hR : 0 < R)
    (hcompactx : IsCompact (riemannianClosedBallOf g x R))
    (hcompacty : IsCompact (riemannianClosedBallOf g y R))
    (hsmall : K ^ 2 * R ^ 2 < (Real.pi / 2) ^ 2)
    (hinjx : InjOn (framedExpMap g x) (Metric.ball (0 : E) R))
    (hinjy : InjOn (framedExpMap g y) (Metric.ball (0 : E) R))
    (hsecx : ∀ z ∈ riemannianBallOf g x R, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2)
    (hsecy : ∀ z ∈ riemannianBallOf g y R, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2)
    (γ : ℝ → M) {T : Set ℝ} {a b : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I (2 : ℕ∞) γ T)
    (hT : IsOpen T) (hab : a ≤ b) (hseg : Icc a b ⊆ T)
    (hγx : MapsTo γ (Icc a b) (riemannianBallOf g x R))
    (hγy : MapsTo γ (Icc a b) (riemannianBallOf g y R))
    {A B L : ℝ}
    (hA : ∀ t ∈ Icc a b, (riemannianEDistOf g x (γ t)).toReal ≤ A)
    (hB : ∀ t ∈ Icc a b, (riemannianEDistOf g y (γ t)).toReal ≤ B)
    (hL : ∀ t ∈ Icc a b, Real.sqrt (g.inner (γ t)
      (curveVelocity (I := I) γ t) (curveVelocity (I := I) γ t)) ≤ L)
    (P : ∀ t : ℝ, TangentSpace I (γ t))
    (hPdiff : ∀ t ∈ Icc a b, DifferentiableAt ℝ (chartRepAt (I := I) γ P t) t)
    (hPpar : ∀ t ∈ Icc a b, covDerivAlong (I := I) g γ P t = 0)
    (hPa : P a =
      gradFun g (fun z => (1 / 2 : ℝ) * (riemannianEDistOf g x z).toReal ^ 2) (γ a) -
      gradFun g (fun z => (1 / 2 : ℝ) * (riemannianEDistOf g y z).toReal ^ 2) (γ a)) :
    let Z :=
      gradFun g (fun z => (1 / 2 : ℝ) * (riemannianEDistOf g x z).toReal ^ 2) (γ b) -
      gradFun g (fun z => (1 / 2 : ℝ) * (riemannianEDistOf g y z).toReal ^ 2) (γ b) - P b
    Real.sqrt (g.inner (γ b) Z Z) ≤ K ^ 2 * (A ^ 2 + B ^ 2) * L * (b - a) := by
  have hfx := contMDiffOn_squaredDistance_of_framedExpMap g x hR hinjx
    (isLocalDiffeomorphOn_framedExpMap_of_sectional_bound g x hinjx hsmall hsecx)
  have hfy := contMDiffOn_squaredDistance_of_framedExpMap g y hR hinjy
    (isLocalDiffeomorphOn_framedExpMap_of_sectional_bound g y hinjy hsmall hsecy)
  have hA0 : 0 ≤ A := ENNReal.toReal_nonneg.trans (hA a (left_mem_Icc.mpr hab))
  have hB0 : 0 ≤ B := ENNReal.toReal_nonneg.trans (hB a (left_mem_Icc.mpr hab))
  let speed := fun t => Real.sqrt (g.inner (γ t)
    (curveVelocity (I := I) γ t) (curveVelocity (I := I) γ t))
  have hspeed : IntervalIntegrable speed volume a b := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    exact Geodesic.speedSqrt_integrableOn_Icc_of_C1 g hab
      ((hγ.mono hseg).of_le (by norm_num))
  have hi : IntervalIntegrable (fun t => (K ^ 2 * A ^ 2 + K ^ 2 * B ^ 2) * speed t)
      volume a b := hspeed.const_mul _
  have hbound := norm_grad_difference_sub_parallel_le_integral g γ
    (isOpen_lt (continuous_riemannianEDist g x) continuous_const) hfx
    (isOpen_lt (continuous_riemannianEDist g y) continuous_const) hfy
    hγ hT hab hseg hγx hγy P hPdiff hPpar hPa
    (C := fun _ => K ^ 2 * A ^ 2) (D := fun _ => K ^ 2 * B ^ 2)
    (fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (fun t ht w => (abs_squaredDistance_hess_sub_inner_le_of_framed_compact_ball
      g x hR hcompactx hsmall hinjx hsecx (hγx ht) w).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((sq_le_sq₀ ENNReal.toReal_nonneg hA0).mpr (hA t ht))
          (sq_nonneg K)) (metric_inner_self_nonneg g _ _)))
    (fun t ht w => (abs_squaredDistance_hess_sub_inner_le_of_framed_compact_ball
      g y hR hcompacty hsmall hinjy hsecy (hγy ht) w).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((sq_le_sq₀ ENNReal.toReal_nonneg hB0).mpr (hB t ht))
          (sq_nonneg K)) (metric_inner_self_nonneg g _ _))) hi
  apply hbound.trans
  calc
    _ ≤ ∫ _t in a..b, (K ^ 2 * A ^ 2 + K ^ 2 * B ^ 2) * L :=
      intervalIntegral.integral_mono_on hab hi intervalIntegrable_const
        (fun t ht => mul_le_mul_of_nonneg_left (hL t ht) (by positivity))
    _ = _ := by rw [intervalIntegral.integral_const]; simp only [smul_eq_mul]; ring

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end

/-! # Two fixed distance potentials along a radial curve from a third point -/
noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential Variation CovariantDerivativeAlong VolumeComparison
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A third-point radial segment stays in both potential windows when its
initial distances plus length do. The gradient error uses these physical bounds. -/
theorem squaredDistance_grad_difference_sub_parallel_le_along_radial_curve
    (g : SmoothRiemannianMetric I M) (x b y : M) {K R : ℝ} (hR : 0 < R)
    (hcompactx : IsCompact (riemannianClosedBallOf g x R))
    (hcompactb : IsCompact (riemannianClosedBallOf g b R))
    (hsmall : K ^ 2 * R ^ 2 < (Real.pi / 2) ^ 2)
    (hinjx : InjOn (framedExpMap g x) (Metric.ball (0 : E) R))
    (hinjb : InjOn (framedExpMap g b) (Metric.ball (0 : E) R))
    (hsecx : ∀ z ∈ riemannianBallOf g x R, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2)
    (hsecb : ∀ z ∈ riemannianBallOf g b R, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2)
    (v : TangentSpace I y) (hv : v ∈ expDomain g y)
    (hxyfin : riemannianEDistOf g x y ≠ ⊤)
    (hbyfin : riemannianEDistOf g b y ≠ ⊤)
    {A B L : ℝ} (hxy : (riemannianEDistOf g x y).toReal ≤ A)
    (hby : (riemannianEDistOf g b y).toReal ≤ B)
    (hL : Real.sqrt (g.inner y v v) ≤ L)
    (hAR : A + L < R) (hBR : B + L < R)
    (P : ∀ t : ℝ, TangentSpace I (radialCurve (I := I) g y (v : E) t))
    (hPdiff : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ
      (chartRepAt (I := I) (radialCurve (I := I) g y (v : E)) P t) t)
    (hPpar : ∀ t ∈ Icc (0 : ℝ) 1,
      covDerivAlong (I := I) g (radialCurve (I := I) g y (v : E)) P t = 0)
    (hP0 : (P 0 : E) =
      gradFun g (fun z => (1 / 2 : ℝ) * (riemannianEDistOf g x z).toReal ^ 2) y -
      gradFun g (fun z => (1 / 2 : ℝ) * (riemannianEDistOf g b z).toReal ^ 2) y) :
    let q := expMap g y v
    let Z :=
      gradFun g (fun z => (1 / 2 : ℝ) * (riemannianEDistOf g x z).toReal ^ 2) q -
      gradFun g (fun z => (1 / 2 : ℝ) * (riemannianEDistOf g b z).toReal ^ 2) q -
      (show TangentSpace I q from (P 1 : E))
    Real.sqrt (g.inner q Z Z) ≤ K ^ 2 * ((A + L) ^ 2 + (B + L) ^ 2) * L := by
  let γ := radialCurve (I := I) g y (v : E)
  obtain ⟨hT, hseg, hγ, hspeed⟩ := radialCurve_local_data g y v hv
  have hlen0 : 0 ≤ Real.sqrt (g.inner y v v) := Real.sqrt_nonneg _
  have hbounds (z : M) (hzy : riemannianEDistOf g z y ≠ ⊤)
      {C : ℝ} (hzyC : (riemannianEDistOf g z y).toReal ≤ C)
      (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      riemannianEDistOf g z (γ t) ≠ ⊤ ∧
        (riemannianEDistOf g z (γ t)).toReal ≤ C + L := by
    obtain ⟨hf, hb⟩ := riemannianEDist_radialCurve_toReal_le g y z v hv hzy ht
    exact ⟨hf, hb.trans (add_le_add hzyC
      ((mul_le_of_le_one_left hlen0 ht.2).trans hL))⟩
  have hmem (z : M) (hzy : riemannianEDistOf g z y ≠ ⊤)
      {C : ℝ} (hzyC : (riemannianEDistOf g z y).toReal ≤ C) (hCR : C + L < R) :
      MapsTo γ (Icc (0 : ℝ) 1) (riemannianBallOf g z R) := by
    intro t ht
    obtain ⟨hf, hb⟩ := hbounds z hzy hzyC t ht
    apply (ENNReal.toReal_lt_toReal hf ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal hR.le]
    exact hb.trans_lt hCR
  have hPinit : P 0 =
      gradFun g (fun z => (1 / 2 : ℝ) * (riemannianEDistOf g x z).toReal ^ 2) (γ 0) -
      gradFun g (fun z => (1 / 2 : ℝ) * (riemannianEDistOf g b z).toReal ^ 2) (γ 0) := by
    have hγ0 : γ 0 = y := radialCurve_zero g y (v : E)
    rw [hP0, hγ0]
  have hb := squaredDistance_grad_difference_sub_parallel_le_of_framed_normal_balls_along_curve
    g x b hR hcompactx hcompactb hsmall hinjx hinjb hsecx hsecb
    γ hγ hT zero_le_one hseg (hmem x hxyfin hxy hAR) (hmem b hbyfin hby hBR)
    (fun t ht => (hbounds x hxyfin hxy t ht).2)
    (fun t ht => (hbounds b hbyfin hby t ht).2)
    (fun t ht => (hspeed t ht).trans_le hL) P hPdiff hPpar hPinit
  let W : M → E := fun q =>
    gradFun g (fun z => (1 / 2 : ℝ) * (riemannianEDistOf g x z).toReal ^ 2) q -
    gradFun g (fun z => (1 / 2 : ℝ) * (riemannianEDistOf g b z).toReal ^ 2) q
  let Q : E := P 1
  let G : M → E → E → ℝ := fun a v w => g.inner a v w
  change Real.sqrt (G (γ 1) (W (γ 1) - Q) (W (γ 1) - Q)) ≤ _ at hb
  have hγ1 : γ 1 = expMap g y v := radialCurve_one g y (v : E)
  rw [hγ1, sub_zero, mul_one] at hb
  exact hb

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end
