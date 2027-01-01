/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.UniformNormalChartTransition
import HarmonicMaps.Geometry.Riemannian.ShortEndpointHessian
import HarmonicMaps.Topology.Manifold.PartialDiffeomorphCorestriction

/-! # Radial transport for the same supplied original-open normal charts

The ambient-chart and sourcewise-corestriction argument identifies the same
supplied original-open normal charts. The original supplied charts remain
literal inputs. The auxiliary ambient charts are only proof devices, and the
actual radial parallel-field provenance of the one retained isometry is kept.
No map, weak derivative, energy budget or score is involved.
-/

noncomputable section
open Bundle Manifold Set Metric DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

open Exponential Variation VolumeComparison CovariantDerivativeAlong

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The same two supplied normal charts into the original open domain admit
one radial parallel isometry and the uniform transition estimates. The inverse
vector has its actual exponential domain, endpoint and original metric norm.
The isometry is chosen before every subsequent radius and coordinate query. -/
theorem exists_retained_open_normal_chart_transition_comparison
    (g : SmoothRiemannianMetric I M) (p : M) (U : TopologicalSpace.Opens M)
    {K ι : ℝ} (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ y ∈ riemannianBallOf g p (3 / 2),
      ENNReal.ofReal ι ≤ framedInjRadius g y)
    (hsec : ∀ z ∈ riemannianBallOf g p 2, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2) :
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    ∀ x : U, x.val ∈ riemannianBallOf g p 1 →
    ∀ y : U, y.val ∈ riemannianBallOf g p 1 →
      y.val ∈ riemannianClosedBallOf g x.val (ρ / 4) →
    ∀ Ψx Ψy : PartialDiffeomorph 𝓘(ℝ, E) I E U ∞,
      Ψx.source = ball (0 : E) (2 * ρ) →
      Ψx.target = Subtype.val ⁻¹' riemannianBallOf g x.val (2 * ρ) →
      (∀ z ∈ Ψx.source, (Ψx z : M) = framedExpMap g x.val z) →
      Ψy.source = ball (0 : E) (2 * ρ) →
      Ψy.target = Subtype.val ⁻¹' riemannianBallOf g y.val (2 * ρ) →
      (∀ z ∈ Ψy.source, (Ψy z : M) = framedExpMap g y.val z) →
    let a := Ψx.symm y
    ∃ Axy : E ≃ₗᵢ[ℝ] E,
      y ∈ Ψx.target ∧
      a ∈ Ψx.source ∧
      riemannianEDistOf g x.val y.val ≠ ⊤ ∧
      ‖a‖ = (riemannianEDistOf g x.val y.val).toReal ∧
      normalFrame g x.val a ∈ expDomain g x.val ∧
      framedExpMap g x.val a = y.val ∧
      (Ψx.trans Ψy.symm) a = (0 : E) ∧
      (∀ w : E,
        ∃ P : ∀ t : ℝ, TangentSpace I
            (radialCurve (I := I) g x.val (normalFrame g x.val a) t),
          (P 0 : E) = normalFrame g x.val w ∧
          (∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ
            (chartRepAt (I := I)
              (radialCurve (I := I) g x.val (normalFrame g x.val a)) P t) t) ∧
          (∀ t ∈ Icc (0 : ℝ) 1,
            covDerivAlong (I := I) g
              (radialCurve (I := I) g x.val (normalFrame g x.val a)) P t = 0) ∧
          (P 1 : E) = normalFrame g y.val (Axy w)) ∧
      ∀ r : ℝ, 0 < r → r ≤ ρ / 4 → ‖a‖ ≤ r →
        ∀ z ∈ closedBall (0 : E) r,
          z ∈ (Ψx.trans Ψy.symm).source ∧
          ‖fderiv ℝ (Ψx.trans Ψy.symm) z -
            Axy.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 64 * K ^ 2 * r ^ 2 ∧
          ‖(Ψx.trans Ψy.symm) z - Axy (z - a)‖ ≤
            64 * K ^ 2 * r ^ 2 * ‖z - a‖ := by
  intro ρ x hx y hy hxy Ψx Ψy hxsrc hxtgt hvalx hysrc hytgt hvaly
  let a := Ψx.symm y
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hyball : y.val ∈ riemannianBallOf g x.val (2 * ρ) :=
    hxy.trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 2 * ρ)).mpr (by linarith only [hρ]))
  have hytarget : y ∈ Ψx.target := by
    rw [hxtgt]
    exact hyball
  have hasource : a ∈ Ψx.source := Ψx.map_target hytarget
  have hfinite : riemannianEDistOf g x.val y.val ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hxy
  -- Retain the full normal-window inverse data, not just its chart existence.
  have hnormal (b : M) (hb : b ∈ riemannianBallOf g p 1) :
      ∃ F : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞,
        F.source = ball (0 : E) (2 * ρ) ∧
        F.target = riemannianBallOf g b (2 * ρ) ∧ F.toFun = framedExpMap g b ∧
        ∀ q ∈ riemannianBallOf g b (2 * ρ),
          ‖F.symm q‖ = (riemannianEDistOf g b q).toReal ∧
          normalFrame g b (F.symm q) ∈ expDomain g b := by
    obtain ⟨_, _, hshort⟩ :=
      squaredDistance_hessian_bound_at_short_endpoint_on_buffered_uniform_ball
        g p hK hι hinj hsec
    have hbbuffer : b ∈ riemannianBallOf g p (5 / 4) :=
      riemannianBallOf_mono g p (by norm_num) hb
    obtain ⟨_, _, _, _, _, _, _, hi, hl, _, _⟩ :=
      hshort b hbbuffer b 0 le_rfl hρ.le
        (by simp only [riemannianEDistOf_self, ENNReal.ofReal_zero, le_refl])
    have hsub : ball (0 : E) (2 * ρ) ⊆ ball (0 : E) (4 * ρ) :=
      ball_subset_ball (by linarith only [hρ])
    exact exists_framedExpMap_partialDiffeomorph_on_ball
      g b (by positivity : 0 < 2 * ρ) (hi.mono hsub) (fun z => hl ⟨z, hsub z.2⟩)
  obtain ⟨Fx, hFxs, hFxt, hFx, hFxinv⟩ := hnormal x.val hx
  obtain ⟨Fy, hFys, hFyt, hFy, _⟩ := hnormal y.val hy
  have hsx : Ψx.source = Fx.source := hxsrc.trans hFxs.symm
  have hsy : Ψy.source = Fy.source := hysrc.trans hFys.symm
  have hvxF (z : E) (hz : z ∈ Fx.source) : (Ψx z : M) = Fx z :=
    (hvalx z (hsx.symm ▸ hz)).trans (congrFun hFx z).symm
  have hvyF (z : E) (hz : z ∈ Fy.source) : (Ψy z : M) = Fy z :=
    (hvaly z (hsy.symm ▸ hz)).trans (congrFun hFy z).symm
  have hty : Ψy.target = Subtype.val ⁻¹' Fy.target := by rw [hytgt, hFyt]
  have haF : a = Fx.symm y.val :=
    Topology.PartialDiffeomorph.symm_apply_eq_of_sourcewise_corestriction
      Fx U Ψx hsx hvxF hytarget
  have haF' : Ψx.symm.toPartialEquiv y = Fx.symm.toPartialEquiv y.val := haF
  have hanorm : ‖a‖ = (riemannianEDistOf g x.val y.val).toReal := by
    simpa only [← haF] using (hFxinv y.val hyball).1
  have hadomain : normalFrame g x.val a ∈ expDomain g x.val := by
    simpa only [← haF] using (hFxinv y.val hyball).2
  have haendpoint : framedExpMap g x.val a = y.val :=
    (hvalx a hasource).symm.trans (congrArg Subtype.val (Ψx.right_inv hytarget))
  obtain ⟨Axy, hparallel, hgeoF⟩ :=
    exists_retained_uniform_normal_chart_transition_comparison
      g p hK hι hinj hsec x.val hx y.val hxy
        Fx Fy hFxs hFxt hFx hFys hFyt hFy
  have hzysource : (0 : E) ∈ Ψy.source := by
    rw [hysrc]
    exact mem_ball_self (by positivity)
  have hzero : Ψy 0 = y := by
    apply Subtype.ext
    rw [hvaly 0 hzysource]
    simp only [framedExpMap_apply, map_zero, expMap_zero]
  have hanchor : (Ψx.trans Ψy.symm) a = (0 : E) := by
    change Ψy.symm (Ψx a) = 0
    calc
      _ = Ψy.symm y := congrArg (fun q : U => Ψy.symm q) (Ψx.right_inv hytarget)
      _ = Ψy.symm (Ψy 0) := congrArg (fun q : U => Ψy.symm q) hzero.symm
      _ = 0 := Ψy.left_inv hzysource
  refine ⟨Axy, hytarget, hasource, hfinite, hanorm, hadomain, haendpoint, hanchor, ?_, ?_⟩
  · rw [← haF'] at hparallel
    exact hparallel
  · have hsource :=
      Topology.PartialDiffeomorph.trans_symm_source_eq_of_sourcewise_corestriction
        Fx Fy U Ψx Ψy hsx hty hvxF
    intro r hr hrρ har z hz
    obtain ⟨hzF, hDF, hAF⟩ := hgeoF r hr hrρ (hanorm ▸ har) z hz
    have hzU := hsource.symm ▸ hzF
    have he :=
      Topology.PartialDiffeomorph.trans_symm_apply_eq_of_sourcewise_corestriction
        Fx Fy U Ψx Ψy hsx hsy hvxF hvyF hzU
    have hD :=
      Topology.PartialDiffeomorph.fderiv_trans_symm_eq_of_sourcewise_corestriction
        Fx Fy U Ψx Ψy hsx hsy hvxF hvyF hzU
    refine ⟨hzU, by rwa [hD], ?_⟩
    simpa only [he, haF'] using hAF

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end
