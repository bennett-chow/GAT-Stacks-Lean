/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.LocalNormalChartTriangle
import HarmonicMaps.Geometry.Riemannian.UniformNormalWindow

/-! # Uniform radial triangle transports from original geometry -/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential Variation VolumeComparison CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Curvature
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The actual original geometric bounds give transport comparison on one
uniform neighborhood. Supplied charts and every transport precede maps. -/
theorem exists_retained_uniform_normal_chart_parallel_triangle_comparison
    (g : SmoothRiemannianMetric I M) (p : M) {K ι : ℝ}
    (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ y ∈ riemannianBallOf g p (3 / 2), ENNReal.ofReal ι ≤ framedInjRadius g y)
    (hsec : ∀ z ∈ riemannianBallOf g p 2, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2) :
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    ∀ x ∈ riemannianBallOf g p 1, ∀ y ∈ riemannianClosedBallOf g x (ρ / 4),
    ∀ Fx Fy : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞,
    Fx.source = Metric.ball (0 : E) (2 * ρ) →
    Fx.target = riemannianBallOf g x (2 * ρ) → Fx.toFun = framedExpMap g x →
    Fy.source = Metric.ball (0 : E) (2 * ρ) →
    Fy.target = riemannianBallOf g y (2 * ρ) → Fy.toFun = framedExpMap g y →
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
      ∀ q ∈ riemannianClosedBallOf g x (ρ / 4),
        let z := Fx.symm q
        let c := Fy.symm q
        ∃ Axq Ayq : E ≃ₗᵢ[ℝ] E,
          (∀ w : E,
            ∃ P : ∀ t : ℝ, TangentSpace I
                (radialCurve (I := I) g x (normalFrame g x z) t),
              (P 0 : E) = normalFrame g x w ∧
              (∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ
                (chartRepAt (I := I) (radialCurve (I := I) g x (normalFrame g x z)) P t) t) ∧
              (∀ t ∈ Icc (0 : ℝ) 1,
                covDerivAlong (I := I) g (radialCurve (I := I) g x (normalFrame g x z)) P t = 0) ∧
              (P 1 : E) = normalFrame g q (Axq w)) ∧
          (∀ w : E,
            ∃ P : ∀ t : ℝ, TangentSpace I
                (radialCurve (I := I) g y (normalFrame g y c) t),
              (P 0 : E) = normalFrame g y w ∧
              (∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ
                (chartRepAt (I := I) (radialCurve (I := I) g y (normalFrame g y c)) P t) t) ∧
              (∀ t ∈ Icc (0 : ℝ) 1,
                covDerivAlong (I := I) g (radialCurve (I := I) g y (normalFrame g y c)) P t = 0) ∧
              (P 1 : E) = normalFrame g q (Ayq w)) ∧
          ∀ r : ℝ, 0 < r → r ≤ ρ / 4 →
            (riemannianEDistOf g x y).toReal ≤ r →
            (riemannianEDistOf g x q).toReal ≤ r →
            ‖Axq.toContinuousLinearEquiv.toContinuousLinearMap -
              Ayq.toContinuousLinearEquiv.toContinuousLinearMap.comp
                Axy.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 60 * K ^ 2 * r ^ 2 := by
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  obtain ⟨hρ, hρ1, hgeo⟩ := squaredDistance_potential_on_uniform_ball g p hK hι hinj hsec
  change 0 < ρ at hρ
  change ρ ≤ 1 / 16 at hρ1
  dsimp only
  intro x hx y hy Fx Fy hxsrc hxtgt hFx hysrc hytgt hFy
  have hH : 0 < max (1 : ℝ) K := lt_max_of_lt_left zero_lt_one
  have hρι : ρ ≤ ι / 16 := (min_le_right _ _).trans (min_le_left _ _)
  have hρK : ρ ≤ 1 / (16 * max 1 K) := (min_le_right _ _).trans (min_le_right _ _)
  have h2K : K * (2 * ρ) ≤ 1 / 8 := by
    have hmul := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 16) hH)).mp hρK
    have hcomp := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) K) hρ.le
    nlinarith
  have hsmall : K ^ 2 * (2 * ρ) ^ 2 < (Real.pi / 2) ^ 2 := by
    have hb := (sq_le_sq₀ (mul_nonneg hK (by positivity : 0 ≤ 2 * ρ))
      (by norm_num : (0 : ℝ) ≤ 1 / 8)).mpr h2K
    nlinarith [Real.pi_gt_three]
  have hgeom (b : M) (hb : b ∈ riemannianClosedBallOf g x (ρ / 4)) :
      IsCompact (riemannianClosedBallOf g b (2 * ρ)) ∧
      InjOn (framedExpMap g b) (Metric.ball (0 : E) (2 * ρ)) ∧
      ∀ z ∈ riemannianBallOf g b (2 * ρ), ∀ v w : TangentSpace I z,
        LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2 := by
    have hxb : riemannianEDistOf g x b < ENNReal.ofReal (ρ / 2) :=
      hb.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < ρ / 2)).mpr
        (by linarith))
    have hb3 : b ∈ riemannianBallOf g p (3 / 2) := by
      calc riemannianEDistOf g p b
          ≤ riemannianEDistOf g p x + riemannianEDistOf g x b :=
            riemannianEDistOf_triangle g p x b
        _ < ENNReal.ofReal (1 : ℝ) + ENNReal.ofReal (ρ / 2) := ENNReal.add_lt_add hx hxb
        _ = ENNReal.ofReal (1 + ρ / 2) :=
            (ENNReal.ofReal_add zero_le_one (by positivity)).symm
        _ ≤ ENNReal.ofReal (3 / 2 : ℝ) := ENNReal.ofReal_le_ofReal (by linarith)
    have hg := hgeo b hb3
    have hi : InjOn (framedExpMap g b) (Metric.ball (0 : E) (2 * ρ)) :=
      injOn_framedExpMap_ball_of_ofReal_lt_framedInjRadius g b
        (((ENNReal.ofReal_lt_ofReal_iff hι).mpr (by linarith : 2 * ρ < ι)).trans_le
          (hinj b hb3))
    refine ⟨hg.2.1, hi, ?_⟩
    intro z hz
    apply hsec z (hg.1 ?_)
    exact hz.trans_le (ENNReal.ofReal_le_ofReal (by linarith : 2 * ρ ≤ 4 * ρ))
  exact exists_retained_normal_chart_parallel_triangle_comparison g x y
    (by positivity : 0 < ρ / 4) (by linarith : 4 * (ρ / 4) < 2 * ρ)
    hsmall hgeom hy Fx Fy hxsrc hxtgt hFx hysrc hytgt hFy

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end
