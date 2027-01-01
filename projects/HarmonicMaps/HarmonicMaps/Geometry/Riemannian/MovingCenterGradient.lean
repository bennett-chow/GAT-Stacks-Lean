/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.CompactBallHessian
import HarmonicMaps.Geometry.Riemannian.ExponentialDistance
import DifferentialGeometry.Geometry.Exponential.GaussLemma.Pullback
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

import HarmonicMaps.Geometry.Riemannian.SquaredDistanceSmoothness
import HarmonicMaps.Geometry.Riemannian.GradientDifferenceAlong
import HarmonicMaps.Geometry.Riemannian.CompactBallMinimizingVector
import HarmonicMaps.Geometry.Riemannian.LocalParallelTransport

/-! # Moving centers for the actual squared-distance gradients

The two compact normal balls supply the potentials, Hessian bounds, and
identification of the supplied inverse-exponential initial vector.
No completeness of the source is assumed.
-/
noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature Variation VolumeComparison CovariantDerivativeAlong

private theorem integral_two_center_quadratic (K d ℓ : ℝ) :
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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The actual two-center gradient error along a radial geodesic is bounded
by the integral of the two quadratic Hessian errors, with the exact constants. -/
theorem squaredDistance_grad_difference_sub_parallel_le
    (g : SmoothRiemannianMetric I M) (x y : M) {K R : ℝ} (hR : 0 < R)
    (hcompactx : IsCompact (riemannianClosedBallOf g x R))
    (hcompacty : IsCompact (riemannianClosedBallOf g y R))
    (hsmall : K ^ 2 * R ^ 2 < (Real.pi / 2) ^ 2)
    (hinjx : InjOn (expMap g x) {v : TangentSpace I x | Real.sqrt (g.inner x v v) < R})
    (hinjy : InjOn (expMap g y) {v : TangentSpace I y | Real.sqrt (g.inner y v v) < R})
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
  have hdx t (ht : t ∈ Icc (0 : ℝ) 1) : (riemannianEDistOf g x (γ t)).toReal ≤ t * ℓ := by
    have h := riemannianEDistOf_expMap_le g x (smul_mem_expDomain hv ht)
    rw [sqrt_inner_smul, abs_of_nonneg ht.1] at h
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg ht.1 hℓ0))
  have hdy t (ht : t ∈ Icc (0 : ℝ) 1) : (riemannianEDistOf g y (γ t)).toReal ≤ d + t * ℓ := by
    have h := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨riemannianEDistOf_ne_top g y x, riemannianEDistOf_ne_top g x (γ t)⟩)
      (riemannianEDistOf_triangle g y x (γ t))
    rw [ENNReal.toReal_add (riemannianEDistOf_ne_top g y x)
      (riemannianEDistOf_ne_top g x (γ t)), riemannianEDistOf_comm g y x] at h
    exact h.trans (add_le_add_right (hdx t ht) d)
  have hmem (p q : M) (h : (riemannianEDistOf g p q).toReal < R) : q ∈ riemannianBallOf g p R := by
    apply (ENNReal.toReal_lt_toReal (riemannianEDistOf_ne_top g p q) ENNReal.ofReal_ne_top).mp
    rwa [ENNReal.toReal_ofReal hR.le]
  have hγx : MapsTo γ (Icc (0 : ℝ) 1) (riemannianBallOf g x R) := by
    intro t ht
    apply hmem
    have htℓ := mul_le_of_le_one_left hℓ0 ht.2
    exact (hdx t ht).trans_lt (by dsimp only [d, ℓ] at *; linarith)
  have hγy : MapsTo γ (Icc (0 : ℝ) 1) (riemannianBallOf g y R) := by
    intro t ht
    apply hmem
    exact (hdy t ht).trans_lt
      ((add_le_add_right (mul_le_of_le_one_left hℓ0 ht.2) d).trans_lt hwindow)
  let f := fun z => (1 / 2 : ℝ) * (riemannianEDistOf g x z).toReal ^ 2
  let h := fun z => (1 / 2 : ℝ) * (riemannianEDistOf g y z).toReal ^ 2
  have hf := contMDiffOn_squaredDistance_of_isCompact_closedBall g x hR hcompactx hsmall hinjx hsecx
  have hh := contMDiffOn_squaredDistance_of_isCompact_closedBall g y hR hcompacty hsmall hinjy hsecy
  have hx : x ∈ riemannianBallOf g x R := hmem x x
    (by simpa only [riemannianEDistOf_self, ENNReal.toReal_zero] using hR)
  have hyx : x ∈ riemannianBallOf g y R := hmem y x (by
    rw [riemannianEDistOf_comm g y x]; dsimp only [d, ℓ] at *; linarith)
  have hfx : gradFun g f x = 0 := by
    have h := gradient_squaredDistance_eq_neg_of_expMap_eq g x hR hcompactx hsmall
      hinjx hsecx x hx hinjx 0 (by simpa using hR) (expMap_zero g x)
    simpa only [neg_zero] using! h
  have hhx : gradFun g h x = -u := gradient_squaredDistance_eq_neg_of_expMap_eq
    g y hR hcompacty hsmall hinjy hsecy x hyx hinjx u hu huy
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
    apply (abs_squaredDistance_hess_sub_inner_le_of_isCompact_closedBall g x
      hR hcompactx hsmall hinjx hsecx (hγx ht) w).trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((sq_le_sq₀ ENNReal.toReal_nonneg
        (mul_nonneg ht.1 hℓ0)).mpr (hdx t ht)) (sq_nonneg K))
      (metric_inner_self_nonneg g _ _)
  have hhb t (ht : t ∈ Icc (0 : ℝ) 1) (w : TangentSpace I (γ t)) :
      |hessFun g h (γ t) w w - g.inner (γ t) w w| ≤ D t * g.inner (γ t) w w := by
    apply (abs_squaredDistance_hess_sub_inner_le_of_isCompact_closedBall g y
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
      _ = _ := integral_two_center_quadratic K d ℓ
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
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature Variation VolumeComparison CovariantDerivativeAlong

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Construct the minimizing inverse vectors and radial parallel field for
three prescribed points, and prove the book's exact moving-center bound. -/
theorem exists_squaredDistance_grad_moving_center_comparison
    (g : SmoothRiemannianMetric I M) (x y : M) {K R : ℝ} (hR : 0 < R)
    (hcompactx : IsCompact (riemannianClosedBallOf g x R))
    (hcompacty : IsCompact (riemannianClosedBallOf g y R))
    (hsmall : K ^ 2 * R ^ 2 < (Real.pi / 2) ^ 2)
    (hinjx : InjOn (expMap g x) {v : TangentSpace I x | Real.sqrt (g.inner x v v) < R})
    (hinjy : InjOn (expMap g y) {v : TangentSpace I y | Real.sqrt (g.inner y v v) < R})
    (hsecx : ∀ z ∈ riemannianBallOf g x R, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2)
    (hsecy : ∀ z ∈ riemannianBallOf g y R, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2)
    (q : M) {r : ℝ} (hwindow : 2 * r < R)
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
  have hmem (z : M) (hz : (riemannianEDistOf g x z).toReal ≤ r) :
      z ∈ riemannianBallOf g x R := by
    apply (ENNReal.toReal_lt_toReal (riemannianEDistOf_ne_top g x z)
      ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal hR.le]
    exact hz.trans_lt hrR
  obtain ⟨u, hudom, huy, hulen⟩ :=
    exists_expMap_eq_norm_distance_of_isCompact_closedBall g x hcompactx y (hmem y hxy)
  obtain ⟨v, hvdom, hvq, hvlen⟩ :=
    exists_expMap_eq_norm_distance_of_isCompact_closedBall g x hcompactx q (hmem q hxq)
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
  have hb := squaredDistance_grad_difference_sub_parallel_le g x y hR hcompactx hcompacty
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
