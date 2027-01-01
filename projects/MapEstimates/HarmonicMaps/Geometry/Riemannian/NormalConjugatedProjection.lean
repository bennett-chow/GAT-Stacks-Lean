/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.UniformNormalChartTransition
import HarmonicMaps.Geometry.Riemannian.NormalExponentialInverse
import HarmonicMaps.Geometry.AffineDistance
import HarmonicMaps.Topology.Manifold.PartialDiffeomorphInverseBounds
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import HarmonicMaps.Geometry.ConjugatedAffineProjection

/-!
# Actual affine projection updates in two retained uniform normal charts

The supplied full normal charts are retained. The geometric transition theorem
chooses one actual parallel-transport isometry before every query scale and
affine plane. For `36 * s ≤ ρ`, its query radius is `9 * s`; the conjugation
lemma is applied at scale `2 * s` around the actual inverse coordinate of the
second center. Thus the entire closed eight-radius buffer is inside the same
transition source, and projected points are in the actual inverse domain.

The error is `η = 5184 * K^2 * s^2 ≤ 1/64`. The resulting value and derivative
bounds retain the supplied affine plane and its offset. No new charts, source
completeness, connectedness, stationarity, or second-derivative bound is assumed.

Source: Chow--Jiang--Naber, Chapter6, normal_conjugated_projection_error, V182.
This is a single-update consumer, not a finite-family theorem.
-/

noncomputable section
open Bundle Manifold Set DifferentialGeometry Metric EuclideanGeometry ContinuousLinearMap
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
/-- Actual original geometric bounds control conjugation of every supplied
affine projection in the same retained normal charts. The transport is fixed
before all scales and planes, and the inverse coordinate is the actual metric
distance. The closed buffers include their boundaries. -/
theorem exists_retained_uniform_normal_conjugated_affineProjection_bounds
    (g : SmoothRiemannianMetric I M) (p : M) {K ι : ℝ}
    (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ y ∈ riemannianBallOf g p (3 / 2), ENNReal.ofReal ι ≤ framedInjRadius g y)
    (hsec : ∀ z ∈ riemannianBallOf g p 2, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2) :
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    ∀ x ∈ riemannianBallOf g p 1, ∀ y ∈ riemannianClosedBallOf g x (ρ / 4),
    ∀ Fx Fy : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞,
    Fx.source = ball (0 : E) (2 * ρ) →
    Fx.target = riemannianBallOf g x (2 * ρ) → Fx.toFun = framedExpMap g x →
    Fy.source = ball (0 : E) (2 * ρ) →
    Fy.target = riemannianBallOf g y (2 * ρ) → Fy.toFun = framedExpMap g y →
    let a := Fx.symm y
    let T := Fx.trans Fy.symm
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
      ‖a‖ = (riemannianEDistOf g x y).toReal ∧ a ∈ T.source ∧ T a = 0 ∧
      ∀ s : ℝ, 0 < s → 36 * s ≤ ρ → (riemannianEDistOf g x y).toReal ≤ s →
        let η := 5184 * K ^ 2 * s ^ 2
        0 ≤ η ∧ η ≤ 1 / 64 ∧ ‖a‖ ≤ s ∧ closedBall a (8 * s) ⊆ T.source ∧
        ∀ (L : AffineSubspace ℝ E) [Nonempty L],
          ‖(orthogonalProjection L (0 : E) : E)‖ ≤ s →
          let πL : E → E := fun z => (orthogonalProjection L z : E)
          let proj : E → E := fun z => T.symm (πL (T z))
          let ell : E → E := fun z => a + Axy.symm (πL (Axy (z - a)))
          ∀ z ∈ closedBall (0 : E) s,
            z ∈ T.source ∧ πL (T z) ∈ T.target ∧ proj z ∈ ball a (8 * s) ∧
            T (proj z) = πL (T z) ∧ ContDiffAt ℝ 1 proj z ∧
            fderiv ℝ proj z = (fderiv ℝ T.symm (πL (T z))).comp
              (L.direction.starProjection.comp (fderiv ℝ T z)) ∧
            ‖proj z - ell z‖ ≤ (6 * η / (1 - η)) * s ∧
            ‖fderiv ℝ proj z - Axy.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
              (L.direction.starProjection.comp
                Axy.toContinuousLinearEquiv.toContinuousLinearMap)‖ ≤ 2 * η / (1 - η) := by
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  have hmax : 0 < max (1 : ℝ) K := lt_max_of_lt_left zero_lt_one
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hρK : ρ ≤ 1 / (16 * max 1 K) := (min_le_right _ _).trans (min_le_right _ _)
  have hKρ : K * ρ ≤ 1 / 16 := by
    have hm := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 16) hmax)).mp hρK
    have hc := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) K) hρ.le
    nlinarith
  dsimp only
  intro x hx y hy Fx Fy hxsrc hxtgt hFx hysrc hytgt hFy
  let a : E := Fx.symm y
  let T := Fx.trans Fy.symm
  have hyxt : y ∈ Fx.target := by
    rw [hxtgt]
    exact hy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff
      (by positivity : 0 < 2 * ρ)).mpr (by linarith : ρ / 4 < 2 * ρ))
  have hinjx : InjOn (framedExpMap g x) (ball (0 : E) (2 * ρ)) := by
    intro z hz w hw heq
    apply Fx.injOn (hxsrc.symm ▸ hz) (hxsrc.symm ▸ hw)
    rwa [hFx]
  have hlocx : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (framedExpMap g x) (ball (0 : E) (2 * ρ)) := by
    intro z
    have hz : z.val ∈ Fx.source := hxsrc.symm ▸ z.2
    rw [← hFx]
    exact Fx.isLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ hz
  have haend : framedExpMap g x a = y := by
    rw [← hFx]
    exact Fx.right_inv hyxt
  have hanorm : ‖a‖ = (riemannianEDistOf g x y).toReal := by
    have hn := norm_eq_riemannianEDist_framedExpMap g x hinjx hlocx
      (hxsrc ▸ Fx.map_target hyxt)
    change ‖a‖ = (riemannianEDistOf g x (framedExpMap g x a)).toReal at hn
    rwa [haend] at hn
  have hzero : (0 : E) ∈ Fy.source := by
    rw [hysrc]
    simpa only [mem_ball, dist_self] using (show 0 < 2 * ρ by positivity)
  have hFy0 : Fy (0 : E) = y := by
    rw [hFy, framedExpMap_apply, map_zero, expMap_zero]
  have hysymm : Fy.symm y = (0 : E) := by
    have h := Fy.left_inv hzero
    rwa [hFy0] at h
  have hyyt : y ∈ Fy.target := hFy0 ▸ Fy.map_source hzero
  have hasource : a ∈ T.source := by
    change a ∈ Fx.source ∧ Fx a ∈ Fy.target
    refine ⟨Fx.map_target hyxt, ?_⟩
    have he : Fx a = y := by rw [hFx]; exact haend
    exact he.symm ▸ hyyt
  have hanchor : T a = (0 : E) := by
    change Fy.symm (Fx (Fx.symm y)) = 0
    exact (congrArg Fy.symm (Fx.right_inv hyxt)).trans hysymm
  obtain ⟨Axy, hAxy, hgeo⟩ := exists_retained_uniform_normal_chart_transition_comparison
    g p hK hι hinj hsec x hx y hy Fx Fy hxsrc hxtgt hFx hysrc hytgt hFy
  refine ⟨Axy, hAxy, hanorm, hasource, hanchor, ?_⟩
  intro s hs hsρ hxys
  let η : ℝ := 5184 * K ^ 2 * s ^ 2
  have hη₀ : 0 ≤ η := by dsimp only [η]; positivity
  have hs9 : 9 * s ≤ ρ / 4 := by linarith
  have hK9s : K * (9 * s) ≤ 1 / 64 := by
    have hm := mul_le_mul_of_nonneg_left hs9 hK
    nlinarith
  have hη : η ≤ 1 / 64 := by
    have hb := (sq_le_sq₀ (mul_nonneg hK (by positivity : 0 ≤ 9 * s))
      (by norm_num : (0 : ℝ) ≤ 1 / 64)).mpr hK9s
    have heq : η = 64 * (K * (9 * s)) ^ 2 := by dsimp only [η]; ring
    rw [heq]
    nlinarith
  have han : ‖a‖ ≤ s := hanorm.trans_le hxys
  have hpoint (z : E) (hz : z ∈ closedBall (0 : E) (9 * s)) :
      z ∈ T.source ∧
      ‖fderiv ℝ T z - Axy.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ η := by
    have hb := hgeo (9 * s) (by positivity) hs9 (by linarith) z hz
    refine ⟨hb.1, hb.2.1.trans_eq ?_⟩
    dsimp only [η]
    ring
  have hbuffer : closedBall a (8 * s) ⊆ closedBall (0 : E) (9 * s) := by
    intro z hz
    have hza : ‖z - a‖ ≤ 8 * s := by simpa only [mem_closedBall, dist_eq_norm] using hz
    have hn : ‖z‖ ≤ 9 * s := (norm_le_norm_sub_add z a).trans (by linarith)
    simpa only [mem_closedBall, dist_zero_right] using hn
  have hsource : closedBall a (8 * s) ⊆ T.source := fun z hz => (hpoint z (hbuffer hz)).1
  refine ⟨hη₀, hη, han, hsource, ?_⟩
  intro L hL hoffset
  let πL : E → E := fun z => (orthogonalProjection L z : E)
  let proj : E → E := fun z => T.symm (πL (T z))
  let ell : E → E := fun z => a + Axy.symm (πL (Axy (z - a)))
  let T₁ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E 1 :=
    T.ofLE (by norm_num)
  have hfour : 4 * (2 * s) = 8 * s := by ring
  have hsource' : closedBall a (4 * (2 * s)) ⊆ T₁.source := by
    change closedBall a (4 * (2 * s)) ⊆ T.source
    rw [hfour]
    exact hsource
  have hD (z : E) (hz : z ∈ closedBall a (4 * (2 * s))) :
      ‖fderiv ℝ T₁ z - Axy.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ η := by
    have hz' : z ∈ closedBall a (8 * s) := by simpa only [hfour] using hz
    exact (hpoint z (hbuffer hz')).2
  have hleaf := T₁.conjugated_affineProjection_bounds_of_fderiv_sub_isometry_le
    Axy L (by positivity : 0 < 2 * s) hη₀ (hη.trans (by norm_num))
    hsource' hanchor hD (hoffset.trans (by linarith : s ≤ 2 * s))
  intro z hz
  have hzn : ‖z‖ ≤ s := by simpa only [mem_closedBall, dist_zero_right] using hz
  have hza : z ∈ closedBall a (2 * s) := by
    have hn : ‖z - a‖ ≤ 2 * s := (norm_sub_le z a).trans (by linarith)
    simpa only [mem_closedBall, dist_eq_norm] using hn
  obtain ⟨ht, hp, he, hc, hd, hv, hDerror⟩ := hleaf z hza
  have hz9 : z ∈ closedBall (0 : E) (9 * s) :=
    closedBall_subset_closedBall (by linarith) hz
  refine ⟨(hpoint z hz9).1, ht, ?_, he, hc, hd, ?_, hDerror⟩
  · change proj z ∈ ball a (4 * (2 * s)) at hp
    simpa only [hfour] using hp
  · change ‖proj z - ell z‖ ≤ (6 * η / (1 - η)) * s
    exact hv.trans_eq (by ring)

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end
