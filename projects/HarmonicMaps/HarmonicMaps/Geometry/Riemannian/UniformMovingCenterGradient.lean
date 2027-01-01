/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.MovingCenterGradient
import HarmonicMaps.Geometry.Riemannian.UniformNormalWindow

/-! # Moving-center comparison on the book's uniform normal window -/
noncomputable section
open Set Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential Variation VolumeComparison CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The prescribed curvature and injectivity bounds give the same explicit
radius for all interior centers and the exact moving-center comparison there. -/
theorem exists_squaredDistance_grad_moving_center_comparison_on_uniform_ball
    (g : SmoothRiemannianMetric I M) (p : M) {K ι : ℝ}
    (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ z ∈ riemannianBallOf g p (3 / 2), ENNReal.ofReal ι ≤ framedInjRadius g z)
    (hsec : ∀ z ∈ riemannianBallOf g p 2, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2)
    (x y q : M) (hx : x ∈ riemannianBallOf g p (3 / 2))
    (hy : y ∈ riemannianBallOf g p (3 / 2)) {r : ℝ}
    (hr : r < min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K))))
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
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  obtain ⟨hρ, _, hgeom⟩ := squaredDistance_potential_on_uniform_ball g p hK hι hinj hsec
  have hρι : ρ ≤ ι / 16 := (min_le_right _ _).trans (min_le_left _ _)
  have hρK : ρ ≤ 1 / (16 * max 1 K) := (min_le_right _ _).trans (min_le_right _ _)
  have h2ι : 2 * ρ < ι := by linarith
  have hH : 0 < max (1 : ℝ) K := lt_max_of_lt_left zero_lt_one
  have h2K : K * (2 * ρ) ≤ 1 / 8 := by
    have hmul := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 16) hH)).mp hρK
    have hcomp := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) K) hρ.le
    nlinarith
  have hs : K ^ 2 * (2 * ρ) ^ 2 < (Real.pi / 2) ^ 2 := by
    have hb := (sq_le_sq₀ (mul_nonneg hK (by positivity : 0 ≤ 2 * ρ))
      (by norm_num : (0 : ℝ) ≤ 1 / 8)).mpr h2K
    nlinarith [Real.pi_gt_three]
  have hi (z : M) (hz : z ∈ riemannianBallOf g p (3 / 2)) :
      InjOn (expMap g z) {v : TangentSpace I z | Real.sqrt (g.inner z v v) < 2 * ρ} :=
    (injOn_framedExpMap_iff g z (2 * ρ)).mp
      (injOn_framedExpMap_ball_of_ofReal_lt_framedInjRadius g z
        (((ENNReal.ofReal_lt_ofReal_iff hι).mpr h2ι).trans_le (hinj z hz)))
  have hk (z : M) (hz : z ∈ riemannianBallOf g p (3 / 2)) :
      ∀ a ∈ riemannianBallOf g z (2 * ρ), ∀ v w : TangentSpace I a,
        LinearIndependent ℝ ![v, w] → |sectionalCurvature g a v w| ≤ K ^ 2 := by
    intro a ha
    apply hsec a ((hgeom z hz).1 ?_)
    exact ha.trans_le (ENNReal.ofReal_le_ofReal (by linarith : 2 * ρ ≤ 4 * ρ))
  exact exists_squaredDistance_grad_moving_center_comparison g x y
    (by positivity : 0 < 2 * ρ) (hgeom x hx).2.1 (hgeom y hy).2.1 hs
    (hi x hx) (hi y hy) (hk x hx) (hk y hy) q (by linarith : 2 * r < 2 * ρ) hxy hxq

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end
