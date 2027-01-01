/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.FramedExponentialJacobian
import HarmonicMaps.Analysis.Integration.ParametricOpenDensity
import DifferentialGeometry.Geometry.Metric.SmoothMapLipschitz

/-! # Bounds on a supplied original-domain normal chart

The actual normal-map identity reconstructs the density
and differential bounds on the retained chart. No chart is selected here.
The energy and pairwise-distance consumers use this same geometric lemma.
-/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A supplied actual normal chart on a small curvature window has the
uniform density lower bound and metric differential upper bound. -/
theorem orthonormalParamDensity_lower_and_mfderiv_upper_of_open_normal_chart
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (x : M) (U : TopologicalSpace.Opens M)
    (Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E U ∞) {R K : ℝ}
    (hsrc : Ψ.source = Metric.ball (0 : E) R)
    (hval : ∀ z ∈ Ψ.source, (Ψ z : M) = framedExpMap g x z)
    (hsmall : K ^ 2 * R ^ 2 ≤ 1 / 64)
    (hsec : ∀ q ∈ riemannianBallOf g x R, ∀ v w : TangentSpace I q,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g q v w| ≤ K ^ 2)
    (b : OrthonormalBasis ι ℝ E) :
    (∀ z ∈ Ψ.source, (159 / 160 : ℝ) ^ Module.finrank ℝ E ≤
      orthonormalParamDensity (g.restrictOpen U) Ψ b z) ∧
    ∀ z ∈ Ψ.source, ∀ w : E,
      Real.sqrt ((g.restrictOpen U).inner (Ψ z)
        (mfderiv 𝓘(ℝ, E) I Ψ z w) (mfderiv 𝓘(ℝ, E) I Ψ z w)) ≤
          (161 / 160 : ℝ) * ‖w‖ := by
  have hinj : InjOn (framedExpMap g x) (Metric.ball (0 : E) R) := by
    intro z hz w hw heq
    have hz' : z ∈ Ψ.source := hsrc.symm ▸ hz
    have hw' : w ∈ Ψ.source := hsrc.symm ▸ hw
    apply Ψ.injOn hz' hw'
    apply Subtype.ext
    exact (hval z hz').trans (heq.trans (hval w hw').symm)
  have hδ (z : E) (hz : z ∈ Ψ.source) :
      (2 / 5 : ℝ) * (K ^ 2 * ‖z‖ ^ 2) ≤ 1 / 160 := by
    have hzn : ‖z‖ < R := by
      simpa only [Metric.mem_ball, dist_zero_right] using
        (show z ∈ Metric.ball (0 : E) R from hsrc ▸ hz)
    have hR : 0 < R := (norm_nonneg z).trans_lt hzn
    have hn := mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (norm_nonneg z) hR.le).mpr hzn.le) (sq_nonneg K)
    nlinarith
  have hgerm (z : E) (hz : z ∈ Ψ.source) :
      (fun w => (Ψ w : M)) =ᶠ[𝓝 z] framedExpMap g x :=
    Filter.eventuallyEq_of_mem (Ψ.open_source.mem_nhds hz) hval
  have hdiff (z : E) (hz : z ∈ Ψ.source) :
      mfderiv 𝓘(ℝ, E) I Ψ z = mfderiv 𝓘(ℝ, E) I (framedExpMap g x) z := by
    rw [← DifferentialGeometry.mfderiv_subtypeVal_comp (I := 𝓘(ℝ, E)) (J := I) Ψ z]
    exact (hgerm z hz).mfderiv_eq
  constructor
  · intro z hz
    rw [orthonormalParamDensity_restrictOpen,
      orthonormalParamDensity_congr_of_eventuallyEq g b (hgerm z hz)]
    have hb := framedExpMap_orthonormalParamDensity_bounds g x hinj
      (show K ^ 2 * R ^ 2 ≤ 1 / 2 from by linarith) hsec b z (hsrc ▸ hz)
    exact (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 159 / 160)
      (by linarith [hδ z hz] : (159 / 160 : ℝ) ≤
        1 - (2 / 5 : ℝ) * (K ^ 2 * ‖z‖ ^ 2)) _).trans hb.1
  · intro z hz w
    have hb := (mfderiv_framedExpMap_norm_bounds_of_sectional_bound g x hinj
      (show K ^ 2 * R ^ 2 ≤ 1 / 2 from by linarith) hsec z (hsrc ▸ hz) w).2
    simp only [SmoothRiemannianMetric.restrictOpen_inner]
    rw [hdiff z hz, hval z hz]
    exact hb.trans (mul_le_mul_of_nonneg_right (by linarith [hδ z hz]) (norm_nonneg w))

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end

noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The same normal chart is quantitatively Lipschitz for the intrinsic distance
on the original open domain. Both endpoints and their segment stay in its source. -/
theorem riemannianEDistOf_le_of_open_normal_chart
    (g : SmoothRiemannianMetric I M) (x : M) (U : TopologicalSpace.Opens M)
    (Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E U ∞) {R K : ℝ}
    (hsrc : Ψ.source = Metric.ball (0 : E) R)
    (hval : ∀ z ∈ Ψ.source, (Ψ z : M) = framedExpMap g x z)
    (hsmall : K ^ 2 * R ^ 2 ≤ 1 / 64)
    (hsec : ∀ q ∈ riemannianBallOf g x R, ∀ v w : TangentSpace I q,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g q v w| ≤ K ^ 2)
    {z w : E} (hz : z ∈ Ψ.source) (hw : w ∈ Ψ.source) :
    riemannianEDistOf (g.restrictOpen U) (Ψ z) (Ψ w) ≤
      ENNReal.ofReal ((161 / 160 : ℝ) * dist z w) := by
  let : RiemannianBundle (TangentSpace I : U → Type _) :=
    ⟨(g.restrictOpen U).toRiemannianMetric⟩
  have hA := (orthonormalParamDensity_lower_and_mfderiv_upper_of_open_normal_chart
    g x U Ψ hsrc hval hsmall hsec (stdOrthonormalBasis ℝ E)).2
  have hψ : ContMDiffOn 𝓘(ℝ, E) I 1 Ψ Ψ.source :=
    Ψ.contMDiffOn_toFun.of_le (by norm_num)
  have hspeed : ∀ a ∈ Ψ.source, ∀ v : E,
      ‖mfderivWithin 𝓘(ℝ, E) I Ψ Ψ.source a v‖ₑ ≤
        ENNReal.ofReal ((161 / 160 : ℝ) * ‖v‖) := by
    intro a ha v
    rw [mfderivWithin_of_mem_nhds (Ψ.open_source.mem_nhds ha),
      ← ofReal_norm, norm_eq_sqrt_real_inner]
    exact ENNReal.ofReal_le_ofReal (hA a ha v)
  have hconv : Convex ℝ Ψ.source := by
    rw [hsrc]
    exact convex_ball (0 : E) R
  have hh := DifferentialGeometry.riemannianEDist_le_of_mfderivWithin_le
    hψ (Subset.refl Ψ.source) hspeed (hconv.segment_subset hz hw)
  exact hh

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end
