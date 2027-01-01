/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.FramedExponentialRadial
import HarmonicMaps.Geometry.Riemannian.NormalExponentialInjectivity
import HarmonicMaps.Geometry.Riemannian.NormalExponentialCurvature
import HarmonicMaps.Geometry.Riemannian.FramedCompactBallHessian

/-! # Squared distance on smaller curvature-controlled normal windows -/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The actual squared-distance potential on every strictly smaller normal
ball follows from sectional geometry and exponential injectivity alone. -/
theorem squaredDistance_potential_of_sectional_bound
    (g : SmoothRiemannianMetric I M) (p : M) {K R r : ℝ}
    (hinj : InjOn (framedExpMap g p) (Metric.ball (0 : E) R))
    (hsmall : K ^ 2 * R ^ 2 < (Real.pi / 2) ^ 2)
    (hsec : ∀ z ∈ riemannianBallOf g p R, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2)
    (hr : 0 < r) (hrR : r < R) :
    let f := fun q => (1 / 2 : ℝ) * (riemannianEDistOf g p q).toReal ^ 2
    IsCompact (riemannianClosedBallOf g p r) ∧
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f (riemannianBallOf g p r) ∧
      ∀ q ∈ riemannianBallOf g p r,
        g.inner q (gradientFun g f q) (gradientFun g f q) = 2 * f q ∧
        ∀ v : TangentSpace I q,
          |hessFun g f q v v - g.inner q v v| ≤
            K ^ 2 * (riemannianEDistOf g p q).toReal ^ 2 * g.inner q v v := by
  dsimp only
  have hc := isCompact_riemannianClosedBallOf_of_sectional_bound
    g p hinj hsmall hsec hr.le hrR
  have hi := hinj.mono (Metric.ball_subset_ball hrR.le)
  have hs : K ^ 2 * r ^ 2 < (Real.pi / 2) ^ 2 :=
    (mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ hr.le (hr.trans hrR).le).mpr hrR.le) (sq_nonneg K)).trans_lt hsmall
  have hk : ∀ z ∈ riemannianBallOf g p r, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2 :=
    fun z hz => hsec z (riemannianBallOf_mono g p hrR.le hz)
  have hl := isLocalDiffeomorphOn_framedExpMap_of_sectional_bound g p hi hs hk
  refine ⟨hc, contMDiffOn_squaredDistance_of_framedExpMap g p hr hi hl, ?_⟩
  intro q hq
  refine ⟨?_, fun v => abs_squaredDistance_hess_sub_inner_le_of_framed_compact_ball
    g p hr hc hs hi hk hq v⟩
  obtain ⟨Φ, hsrc, htgt, hΦ, hnorm⟩ :=
    exists_framedExpMap_partialDiffeomorph_on_ball g p hr hi hl
  have hqΦ : q ∈ Φ.target := htgt.symm ▸ hq
  let z : E := Φ.symm q
  have hz : z ∈ Metric.ball (0 : E) r := hsrc ▸ Φ.map_target hqΦ
  have hF : framedExpMap g p z = q := by rw [← hΦ]; exact Φ.right_inv hqΦ
  have hg := mfderiv_framedExpMap_radial_eq_gradient_squaredDistance g p hr hi hl hz
  have hgauss := gauss_lemma_framedExpMap g p z (exp_dom_of_inj g p hi hz)
  rw [hg, hF] at hgauss
  simp only [gradient_eq_gradFun]
  rw [hgauss, real_inner_self_eq_norm_sq, (hnorm q hq).1]
  ring

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end
