/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Topology.Manifold.PartialDiffeomorphTransition
import HarmonicMaps.Geometry.Riemannian.FramedExponentialNormBounds
import HarmonicMaps.Geometry.Riemannian.LocalNormalChartTriangle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-! # Differential comparison through actual metric-orthonormal endpoint frames -/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential Variation VolumeComparison CovariantDerivativeAlong
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [I.Boundaryless] [T2Space M] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem normalFrame_symm_norm_eq_metric
    (g : SmoothRiemannianMetric I M) (q : M) (v : TangentSpace I q) :
    ‖(normalFrame g q).symm v‖ = Real.sqrt (g.inner q v v) := by
  rw [← normalFrame_sqrt g q ((normalFrame g q).symm v)]
  rw [ContinuousLinearEquiv.apply_symm_apply]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem framed_differential_sub_realized_parallel_le
    (g : SmoothRiemannianMetric I M) (p q : M) {K R : ℝ}
    (hinj : InjOn (framedExpMap g p) (Metric.ball (0 : E) R))
    (hsmall : K ^ 2 * R ^ 2 ≤ 1 / 2)
    (hsec : ∀ b ∈ riemannianBallOf g p R, ∀ v w : TangentSpace I b,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g b v w| ≤ K ^ 2)
    (z : E) (hz : z ∈ Metric.ball (0 : E) R)
    (hzq : framedExpMap g p z = q) (A : E ≃ₗᵢ[ℝ] E)
    (hA : ∀ w : E,
      ∃ P : ∀ t : ℝ, TangentSpace I
          (radialCurve (I := I) g p (normalFrame g p z) t),
        (P 0 : E) = normalFrame g p w ∧
        (∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ
          (chartRepAt (I := I) (radialCurve (I := I) g p (normalFrame g p z)) P t) t) ∧
        (∀ t ∈ Icc (0 : ℝ) 1,
          covDerivAlong (I := I) g (radialCurve (I := I) g p (normalFrame g p z)) P t = 0) ∧
        (P 1 : E) = normalFrame g q (A w)) (w : E) :
    ‖(normalFrame g q).symm (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z w) - A w‖ ≤
      (2 / 5 : ℝ) * (K ^ 2 * ‖z‖ ^ 2) * ‖w‖ := by
  obtain ⟨P, hP0, hPD, hPpar, hP1⟩ := hA w
  have hb := mfderiv_framedExpMap_sub_parallel_le_of_sectional_bound
    g p hinj hsmall hsec z hz w P hPD hPpar hP0
  let D : E := mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z w
  let G : M → E → E → ℝ := fun a v u => g.inner a v u
  let pval : ℝ → E := fun t => P t
  have hpval : pval 1 = (normalFrame g q (A w) : E) := hP1
  change Real.sqrt (G (framedExpMap g p z) (D - pval 1) (D - pval 1)) ≤ _ at hb
  rw [hzq, hpval] at hb
  let Dt : TangentSpace I q := show E from D
  have hn := normalFrame_symm_norm_eq_metric g q (Dt - normalFrame g q (A w))
  rw [map_sub, ContinuousLinearEquiv.symm_apply_apply] at hn
  rw [hn]
  exact hb

omit [FiniteDimensional ℝ E] in
private theorem norm_linear_transition_sub_isometry_le
    (Lx Ly D : E →L[ℝ] E) (A Ax Ay : E ≃ₗᵢ[ℝ] E) {ε : ℝ}
    (hε : 0 ≤ ε)
    (hchain : ∀ w, Ly (D w) = Lx w)
    (hlower : ∀ w, (159 / 160 : ℝ) * ‖w‖ ≤ ‖Ly w‖)
    (hx : ∀ w, ‖Lx w - Ax w‖ ≤ (2 / 5 : ℝ) * ε * ‖w‖)
    (hy : ∀ w, ‖Ly w - Ay w‖ ≤ (8 / 5 : ℝ) * ε * ‖w‖)
    (htri : ‖Ax.toContinuousLinearEquiv.toContinuousLinearMap -
      Ay.toContinuousLinearEquiv.toContinuousLinearMap.comp
        A.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 60 * ε) :
    ‖D - A.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 64 * ε := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  have ht := (ContinuousLinearMap.le_opNorm
    (Ax.toContinuousLinearEquiv.toContinuousLinearMap -
      Ay.toContinuousLinearEquiv.toContinuousLinearMap.comp
        A.toContinuousLinearEquiv.toContinuousLinearMap) w).trans
      (mul_le_mul_of_nonneg_right htri (norm_nonneg w))
  change ‖Ax w - Ay (A w)‖ ≤ 60 * ε * ‖w‖ at ht
  have ht₁ := norm_sub_le_norm_sub_add_norm_sub (Lx w) (Ax w) (Ay (A w))
  have ht₂ := norm_sub_le_norm_sub_add_norm_sub (Lx w) (Ay (A w)) (Ly (A w))
  have hyl := hy (A w)
  rw [A.norm_map] at hyl
  rw [norm_sub_rev (Ay (A w)) (Ly (A w))] at ht₂
  have hlo := hlower (D w - A w)
  rw [map_sub, hchain] at hlo
  change ‖D w - A w‖ ≤ 64 * ε * ‖w‖
  nlinarith [hx w, mul_nonneg hε (norm_nonneg w)]

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end

/-! # Differential comparison through actual metric-orthonormal endpoint frames -/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential Variation VolumeComparison CovariantDerivativeAlong
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem normal_chart_transition_derivative_le_of_parallel_triangle
    (g : SmoothRiemannianMetric I M) (x y : M) {K R r : ℝ}
    (hinjx : InjOn (framedExpMap g x) (Metric.ball (0 : E) R))
    (hinjy : InjOn (framedExpMap g y) (Metric.ball (0 : E) R))
    (hsmall : K ^ 2 * R ^ 2 ≤ 1 / 64)
    (hsecx : ∀ q ∈ riemannianBallOf g x R, ∀ v w : TangentSpace I q,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g q v w| ≤ K ^ 2)
    (hsecy : ∀ q ∈ riemannianBallOf g y R, ∀ v w : TangentSpace I q,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g q v w| ≤ K ^ 2)
    (Fx Fy : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    (hxsrc : Fx.source = Metric.ball (0 : E) R) (hFx : Fx.toFun = framedExpMap g x)
    (hysrc : Fy.source = Metric.ball (0 : E) R) (hFy : Fy.toFun = framedExpMap g y)
    (z : E) (hz : z ∈ Fx.source) (hq : Fx z ∈ Fy.target)
    (hzn : ‖z‖ ≤ r) (hcn : ‖Fy.symm (Fx z)‖ ≤ 2 * r)
    (A Axq Ayq : E ≃ₗᵢ[ℝ] E)
    (hAxq : ∀ w : E,
      ∃ P : ∀ t : ℝ, TangentSpace I
          (radialCurve (I := I) g x (normalFrame g x z) t),
        (P 0 : E) = normalFrame g x w ∧
        (∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ
          (chartRepAt (I := I) (radialCurve (I := I) g x (normalFrame g x z)) P t) t) ∧
        (∀ t ∈ Icc (0 : ℝ) 1,
          covDerivAlong (I := I) g (radialCurve (I := I) g x (normalFrame g x z)) P t = 0) ∧
        (P 1 : E) = normalFrame g (Fx z) (Axq w))
    (hAyq : ∀ w : E,
      ∃ P : ∀ t : ℝ, TangentSpace I
          (radialCurve (I := I) g y (normalFrame g y (Fy.symm (Fx z))) t),
        (P 0 : E) = normalFrame g y w ∧
        (∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ
          (chartRepAt (I := I)
            (radialCurve (I := I) g y (normalFrame g y (Fy.symm (Fx z)))) P t) t) ∧
        (∀ t ∈ Icc (0 : ℝ) 1,
          covDerivAlong (I := I) g
            (radialCurve (I := I) g y (normalFrame g y (Fy.symm (Fx z)))) P t = 0) ∧
        (P 1 : E) = normalFrame g (Fx z) (Ayq w))
    (htri : ‖Axq.toContinuousLinearEquiv.toContinuousLinearMap -
      Ayq.toContinuousLinearEquiv.toContinuousLinearMap.comp
        A.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 60 * K ^ 2 * r ^ 2) :
    ‖fderiv ℝ (Fx.trans Fy.symm) z - A.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤
      64 * K ^ 2 * r ^ 2 := by
  let q := Fx z
  let c := Fy.symm q
  let D := fderiv ℝ (Fx.trans Fy.symm) z
  let Lx : E →L[ℝ] E := (normalFrame g q).symm.toContinuousLinearMap.comp
    (mfderiv 𝓘(ℝ, E) I (framedExpMap g x) z)
  let Ly : E →L[ℝ] E := (normalFrame g q).symm.toContinuousLinearMap.comp
    (mfderiv 𝓘(ℝ, E) I (framedExpMap g y) c)
  have hzb : z ∈ Metric.ball (0 : E) R := hxsrc ▸ hz
  have hcb : c ∈ Metric.ball (0 : E) R := hysrc ▸ Fy.map_target hq
  have hxq : framedExpMap g x z = q := by
    change framedExpMap g x z = Fx z
    rw [← hFx]
  have hyq : framedExpMap g y c = q := by
    rw [← hFy]
    exact Fy.right_inv hq
  have hT : z ∈ (Fx.trans Fy.symm).source := ⟨hz, hq⟩
  have hhalf : K ^ 2 * R ^ 2 ≤ 1 / 2 := hsmall.trans (by norm_num)
  have hr : 0 ≤ r := (norm_nonneg z).trans hzn
  have hchain (w : E) : Ly (D w) = Lx w := by
    have h := PartialDiffeomorph.mfderiv_trans_symm_apply Fx Fy hT w
    have hdx := mfderiv_congr (I := 𝓘(ℝ, E)) (I' := I) (x := z) hFx
    have hdy := mfderiv_congr (I := 𝓘(ℝ, E)) (I' := I) (x := c) hFy
    change (mfderiv 𝓘(ℝ, E) I Fy c (D w) : E) =
      mfderiv 𝓘(ℝ, E) I Fx z w at h
    rw [hdy, hdx] at h
    exact congrArg (normalFrame g q).symm h
  have hlower (w : E) : (159 / 160 : ℝ) * ‖w‖ ≤ ‖Ly w‖ := by
    have hb := (mfderiv_framedExpMap_norm_bounds_of_sectional_bound
      g y hinjy hhalf hsecy c hcb w).1
    have hcR : ‖c‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hcb
    have hR : 0 < R := (norm_nonneg c).trans_lt hcR
    have hs := mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (norm_nonneg c) hR.le).mpr hcR.le) (sq_nonneg K)
    have hδ : (2 / 5 : ℝ) * (K ^ 2 * ‖c‖ ^ 2) ≤ 1 / 160 := by nlinarith
    have hδw := mul_le_mul_of_nonneg_right hδ (norm_nonneg w)
    let v : E := mfderiv 𝓘(ℝ, E) I (framedExpMap g y) c w
    have hn := normalFrame_symm_norm_eq_metric g q
      (show TangentSpace I q from v)
    let G : M → E → E → ℝ := fun b v u => g.inner b v u
    change (1 - (2 / 5 : ℝ) * (K ^ 2 * ‖c‖ ^ 2)) * ‖w‖ ≤
      Real.sqrt (G (framedExpMap g y c) v v) at hb
    rw [hyq] at hb
    change ‖Ly w‖ = Real.sqrt (G q v v) at hn
    rw [← hn] at hb
    nlinarith
  have hx (w : E) : ‖Lx w - Axq w‖ ≤ (2 / 5 : ℝ) * (K ^ 2 * r ^ 2) * ‖w‖ := by
    have hb := framed_differential_sub_realized_parallel_le
      g x q hinjx hhalf hsecx z hzb hxq Axq hAxq w
    apply hb.trans
    gcongr
  have hy (w : E) : ‖Ly w - Ayq w‖ ≤ (8 / 5 : ℝ) * (K ^ 2 * r ^ 2) * ‖w‖ := by
    have hb := framed_differential_sub_realized_parallel_le
      g y q hinjy hhalf hsecy c hcb hyq Ayq hAyq w
    calc ‖Ly w - Ayq w‖ ≤ (2 / 5 : ℝ) * (K ^ 2 * ‖c‖ ^ 2) * ‖w‖ := hb
      _ ≤ (2 / 5 : ℝ) * (K ^ 2 * (2 * r) ^ 2) * ‖w‖ := by gcongr
      _ = (8 / 5 : ℝ) * (K ^ 2 * r ^ 2) * ‖w‖ := by ring
  have h := norm_linear_transition_sub_isometry_le Lx Ly D A Axq Ayq
    (mul_nonneg (sq_nonneg K) (sq_nonneg r)) hchain hlower hx hy
    (by simpa only [mul_assoc] using htri)
  simpa only [mul_assoc] using h

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end

/-!
# Differential and affine comparison of retained normal charts

The orthogonal transport is chosen once, before every query radius and point.
 The affine estimate follows directly from the convex mean-value theorem.
-/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential Variation VolumeComparison CovariantDerivativeAlong
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]


attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Two retained full normal charts have one actual radial transport between
their centers, with uniform differential and affine errors on every smaller
closed ball containing the second center. -/
theorem exists_retained_normal_chart_transition_comparison
    (g : SmoothRiemannianMetric I M) (x y : M) {K R S : ℝ}
    (hS : 0 < S) (hbuffer : 4 * S < R)
    (hsmall : K ^ 2 * R ^ 2 ≤ 1 / 64)
    (hgeom : ∀ b ∈ riemannianClosedBallOf g x S,
      IsCompact (riemannianClosedBallOf g b R) ∧
      InjOn (framedExpMap g b) (Metric.ball (0 : E) R) ∧
      ∀ z ∈ riemannianBallOf g b R, ∀ v w : TangentSpace I z,
        LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2)
    (hy : y ∈ riemannianClosedBallOf g x S)
    (Fx Fy : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    (hxsrc : Fx.source = Metric.ball (0 : E) R)
    (hxtgt : Fx.target = riemannianBallOf g x R)
    (hFx : Fx.toFun = framedExpMap g x)
    (hysrc : Fy.source = Metric.ball (0 : E) R)
    (hytgt : Fy.target = riemannianBallOf g y R)
    (hFy : Fy.toFun = framedExpMap g y) :
    let a := Fx.symm y
    ∃ Axy : E ≃ₗᵢ[ℝ] E,
      (∀ w : E,
        ∃ P : ∀ t : ℝ, TangentSpace I
            (radialCurve (I := I) g x (normalFrame g x a) t),
          (P 0 : E) = normalFrame g x w ∧
          (∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ
            (chartRepAt (I := I) (radialCurve (I := I) g x (normalFrame g x a)) P t) t) ∧
          (∀ t ∈ Icc (0 : ℝ) 1,
            covDerivAlong (I := I) g (radialCurve (I := I) g x (normalFrame g x a)) P t = 0) ∧
          (P 1 : E) = normalFrame g y (Axy w)) ∧
      ∀ r : ℝ, 0 < r → r ≤ S →
        (riemannianEDistOf g x y).toReal ≤ r →
        ∀ z ∈ Metric.closedBall (0 : E) r,
          z ∈ (Fx.trans Fy.symm).source ∧
          ‖fderiv ℝ (Fx.trans Fy.symm) z -
            Axy.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 64 * K ^ 2 * r ^ 2 ∧
          ‖(Fx.trans Fy.symm) z - Axy (z - a)‖ ≤
            64 * K ^ 2 * r ^ 2 * ‖z - a‖ := by
  dsimp only
  have hR : 0 < R := by linarith
  have hsmall' : K ^ 2 * R ^ 2 < (Real.pi / 2) ^ 2 := by
    nlinarith [Real.pi_gt_three]
  have hxself : x ∈ riemannianClosedBallOf g x S := by
    change riemannianEDistOf g x x ≤ ENNReal.ofReal S
    rw [riemannianEDistOf_self]
    exact bot_le
  obtain ⟨_, hinjx, hsecx⟩ := hgeom x hxself
  obtain ⟨_, hinjy, hsecy⟩ := hgeom y hy
  have hlocx := isLocalDiffeomorphOn_framedExpMap_of_sectional_bound
    g x hinjx hsmall' hsecx
  have hlocy := isLocalDiffeomorphOn_framedExpMap_of_sectional_bound
    g y hinjy hsmall' hsecy
  have hxyfin : riemannianEDistOf g x y ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hy
  have hyR : y ∈ riemannianBallOf g x R :=
    hy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hR).mpr (by linarith))
  have hyxt : y ∈ Fx.target := hxtgt.symm ▸ hyR
  have haR : Fx.symm y ∈ Metric.ball (0 : E) R := hxsrc ▸ Fx.map_target hyxt
  have haend : framedExpMap g x (Fx.symm y) = y := by
    rw [← hFx]
    exact Fx.right_inv hyxt
  have hanorm : ‖Fx.symm y‖ = (riemannianEDistOf g x y).toReal := by
    have h := norm_eq_riemannianEDist_framedExpMap g x hinjx hlocx haR
    rwa [haend] at h
  have hzero : (0 : E) ∈ Fy.source := by
    rw [hysrc]
    simpa only [Metric.mem_ball, dist_self] using hR
  have hFy0 : Fy (0 : E) = y := by
    rw [hFy, framedExpMap_apply, map_zero, expMap_zero]
  have hysymm : Fy.symm y = (0 : E) := by
    have h := Fy.left_inv hzero
    rwa [hFy0] at h
  have hanchor : (Fx.trans Fy.symm) (Fx.symm y) = (0 : E) := by
    change Fy.symm (Fx (Fx.symm y)) = 0
    exact (congrArg Fy.symm (Fx.apply_symm_apply hyxt)).trans hysymm
  obtain ⟨Axy, hAxy, htriangle⟩ :=
    exists_retained_normal_chart_parallel_triangle_comparison g x y
      hS hbuffer hsmall' hgeom hy Fx Fy hxsrc hxtgt hFx hysrc hytgt hFy
  refine ⟨Axy, hAxy, ?_⟩
  intro r hr hrS hxyr
  have hpoint (z : E) (hz : z ∈ Metric.closedBall (0 : E) r) :
      z ∈ (Fx.trans Fy.symm).source ∧
      ‖fderiv ℝ (Fx.trans Fy.symm) z -
        Axy.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 64 * K ^ 2 * r ^ 2 := by
    have hzn : ‖z‖ ≤ r := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hz
    have hzb : z ∈ Metric.ball (0 : E) R := by
      simp only [Metric.mem_ball, dist_zero_right]
      linarith
    have hzs : z ∈ Fx.source := hxsrc.symm ▸ hzb
    have hxz : framedExpMap g x z = Fx z := by rw [← hFx]
    have hxqbound : riemannianEDistOf g x (Fx z) ≤ ENNReal.ofReal ‖z‖ := by
      have h := riemannianEDistOf_expMap_le g x (exp_dom_of_inj g x hinjx hzb)
      rw [normalFrame_sqrt] at h
      change riemannianEDistOf g x (framedExpMap g x z) ≤ ENNReal.ofReal ‖z‖ at h
      rwa [hxz] at h
    have hq : Fx z ∈ riemannianClosedBallOf g x S :=
      hxqbound.trans (ENNReal.ofReal_le_ofReal (hzn.trans hrS))
    have hxqr : (riemannianEDistOf g x (Fx z)).toReal ≤ r := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hxqbound
      rw [ENNReal.toReal_ofReal (norm_nonneg z)] at h
      exact h.trans hzn
    have hxyr' : riemannianEDistOf g x y ≤ ENNReal.ofReal r :=
      (ENNReal.toReal_le_toReal hxyfin ENNReal.ofReal_ne_top).mp
        (by simpa only [ENNReal.toReal_ofReal hr.le] using hxyr)
    have hyqbound : riemannianEDistOf g y (Fx z) ≤ ENNReal.ofReal (2 * r) := by
      calc riemannianEDistOf g y (Fx z)
          ≤ riemannianEDistOf g y x + riemannianEDistOf g x (Fx z) :=
            riemannianEDistOf_triangle g y x (Fx z)
        _ = riemannianEDistOf g x y + riemannianEDistOf g x (Fx z) := by
            rw [riemannianEDistOf_comm g y x]
        _ ≤ ENNReal.ofReal r + ENNReal.ofReal r :=
            add_le_add hxyr' (hxqbound.trans (ENNReal.ofReal_le_ofReal hzn))
        _ = ENNReal.ofReal (2 * r) := by
            rw [← ENNReal.ofReal_add hr.le hr.le]
            congr 1
            ring
    have hyqR : Fx z ∈ riemannianBallOf g y R :=
      hyqbound.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hR).mpr (by linarith))
    have hqt : Fx z ∈ Fy.target := hytgt.symm ▸ hyqR
    have hcb : Fy.symm (Fx z) ∈ Metric.ball (0 : E) R :=
      hysrc ▸ Fy.map_target hqt
    have hcend : framedExpMap g y (Fy.symm (Fx z)) = Fx z := by
      rw [← hFy]
      exact Fy.right_inv hqt
    have hcnorm : ‖Fy.symm (Fx z)‖ = (riemannianEDistOf g y (Fx z)).toReal := by
      have h := norm_eq_riemannianEDist_framedExpMap g y hinjy hlocy hcb
      rwa [hcend] at h
    have hcn : ‖Fy.symm (Fx z)‖ ≤ 2 * r := by
      rw [hcnorm]
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hyqbound
      simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * r)] using h
    obtain ⟨Axq, Ayq, hAxq, hAyq, hbound⟩ := htriangle (Fx z) hq
    have hzback : Fx.symm (Fx z) = z := Fx.symm_apply_apply hzs
    rw [hzback] at hAxq
    refine ⟨⟨hzs, hqt⟩, ?_⟩
    exact normal_chart_transition_derivative_le_of_parallel_triangle
      g x y hinjx hinjy hsmall hsecx hsecy Fx Fy hxsrc hFx hysrc hFy
      z hzs hqt hzn hcn Axy Axq Ayq hAxq hAyq (hbound r hr hrS hxyr hxqr)
  have ha : Fx.symm y ∈ Metric.closedBall (0 : E) r := by
    simpa only [Metric.mem_closedBall, dist_zero_right, hanorm] using hxyr
  have hdiff (z : E) (hz : z ∈ Metric.closedBall (0 : E) r) :
      DifferentiableAt ℝ (Fx.trans Fy.symm) z :=
    ((Fx.trans Fy.symm).mdifferentiableAt (by simp) (hpoint z hz).1).differentiableAt
  intro z hz
  refine ⟨(hpoint z hz).1, (hpoint z hz).2, ?_⟩
  have hmean :
      ‖(Fx.trans Fy.symm) z - (Fx.trans Fy.symm) (Fx.symm y) -
        Axy (z - Fx.symm y)‖ ≤ 64 * K ^ 2 * r ^ 2 * ‖z - Fx.symm y‖ :=
    (convex_closedBall (0 : E) r).norm_image_sub_le_of_norm_fderiv_le'
      hdiff (fun w hw => (hpoint w hw).2) ha hz
  simpa only [hanchor, sub_zero] using hmean

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end
