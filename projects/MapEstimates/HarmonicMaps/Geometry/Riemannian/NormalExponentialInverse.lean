/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Geometry.Exponential.PathLifting
import HarmonicMaps.Geometry.Riemannian.NormalExponentialInjectivity
import HarmonicMaps.Geometry.Riemannian.ExponentialDistance
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.PartialDiffeomorph


/-! # Actual smooth inverse and directions on a prescribed normal ball

Existing local-diffeomorphism gluing retains the entire prescribed ball.
Path lifting identifies its target with the actual metric ball. Injectivity and
smaller open balls identify the inverse norm with the original distance.
-/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A genuine exponential-domain and local-diffeomorphism window maps the full
open tangent ball onto the actual metric ball, without source completeness. -/
theorem image_framedExpMap_ball_eq_riemannianBallOf
    (g : SmoothRiemannianMetric I M) (p : M) {R : ℝ} (hR : 0 < R)
    (hdom : ∀ z ∈ Metric.ball (0 : E) R, normalFrame g p z ∈ expDomain g p)
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (framedExpMap g p) (Metric.ball (0 : E) R)) :
    framedExpMap g p '' Metric.ball (0 : E) R = riemannianBallOf g p R := by
  apply Subset.antisymm
  · rintro q ⟨z, hz, rfl⟩
    have hd := riemannianEDistOf_expMap_le g p (hdom z hz)
    rw [normalFrame_sqrt] at hd
    exact hd.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hR).mpr
      (by simpa only [Metric.mem_ball, dist_zero_right] using hz))
  · intro q hq
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    have hEnorm : IsMetricNorm g := tensor0SBundle_enorm_eq_riemannianBundle_enorm g
    obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := Manifold.exists_lt_of_riemannianEDist_lt
      (show riemannianEDist I p q < ENNReal.ofReal R from hq)
    obtain ⟨η, hη⟩ := exists_isLiftOn_framedExpMap g hEnorm p zero_le_one hγ hγ0 hlen
      hdom hloc
    exact ⟨η 1, hη.mapsTo ⟨zero_le_one, le_rfl⟩,
      ((hη.2.2 1 ⟨zero_le_one, le_rfl⟩).2).trans hγ1⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- On an injective genuine normal window the vector norm equals the actual
ambient Riemannian distance, even on an incomplete or disconnected manifold. -/
theorem norm_eq_riemannianEDist_framedExpMap
    (g : SmoothRiemannianMetric I M) (p : M) {R : ℝ}
    (hinj : InjOn (framedExpMap g p) (Metric.ball (0 : E) R))
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (framedExpMap g p) (Metric.ball (0 : E) R))
    {z : E} (hz : z ∈ Metric.ball (0 : E) R) :
    ‖z‖ = (riemannianEDistOf g p (framedExpMap g p z)).toReal := by
  have hdom : ∀ w ∈ Metric.ball (0 : E) R, normalFrame g p w ∈ expDomain g p :=
    fun _ hw => exp_dom_of_inj g p hinj hw
  have hd := riemannianEDistOf_expMap_le g p (hdom z hz)
  rw [normalFrame_sqrt] at hd
  have hfin : riemannianEDistOf g p (framedExpMap g p z) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hd
  have hzR : ‖z‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hz
  apply le_antisymm
  · by_contra hn
    obtain ⟨s, hds, hsn⟩ := exists_between (lt_of_not_ge hn)
    have hs : 0 < s := ENNReal.toReal_nonneg.trans_lt hds
    have hsR : s < R := hsn.trans hzR
    have hsub : Metric.ball (0 : E) s ⊆ Metric.ball (0 : E) R :=
      Metric.ball_subset_ball hsR.le
    have hqs : framedExpMap g p z ∈ riemannianBallOf g p s :=
      (ENNReal.lt_ofReal_iff_toReal_lt hfin).mpr hds
    have himages := image_framedExpMap_ball_eq_riemannianBallOf g p hs
      (fun w hw => hdom w (hsub hw)) (fun w => hloc ⟨w, hsub w.2⟩)
    obtain ⟨w, hw, hwq⟩ := himages.symm ▸ hqs
    have heq : w = z := hinj (hsub hw) hz hwq
    have hnorm : ‖w‖ < s := by simpa only [Metric.mem_ball, dist_zero_right] using hw
    rw [heq] at hnorm
    exact (not_lt_of_ge hsn.le) hnorm
  · have hh := (ENNReal.toReal_le_toReal hfin ENNReal.ofReal_ne_top).mpr hd
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using hh

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- An injective normal window has one smooth inverse on its entire original
metric ball. Its inverse norm is the actual distance, without completeness,
connectedness, sigma compactness or a loss in the prescribed radius. -/
theorem exists_framedExpMap_partialDiffeomorph_on_ball
    (g : SmoothRiemannianMetric I M) (p : M) {R : ℝ} (hR : 0 < R)
    (hinj : InjOn (framedExpMap g p) (Metric.ball (0 : E) R))
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (framedExpMap g p) (Metric.ball (0 : E) R)) :
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞,
      Φ.source = Metric.ball (0 : E) R ∧
      Φ.target = riemannianBallOf g p R ∧ Φ.toFun = framedExpMap g p ∧
      ∀ q ∈ riemannianBallOf g p R,
        ‖Φ.symm q‖ = (riemannianEDistOf g p q).toReal ∧
        normalFrame g p (Φ.symm q) ∈ expDomain g p := by
  have hdom : ∀ z ∈ Metric.ball (0 : E) R, normalFrame g p z ∈ expDomain g p :=
    fun _ hz => exp_dom_of_inj g p hinj hz
  have himage := image_framedExpMap_ball_eq_riemannianBallOf g p hR hdom hloc
  obtain ⟨Φ, hsrc, htgt, hΦ⟩ :=
    DifferentialGeometry.IsLocalDiffeomorphOn.exists_partialDiffeomorph_of_injOn
      hloc Metric.isOpen_ball ⟨0, by simpa using hR⟩ hinj
  have ht : Φ.target = riemannianBallOf g p R := htgt.trans himage
  refine ⟨Φ, hsrc, ht, hΦ, ?_⟩
  intro q hq
  have hqΦ : q ∈ Φ.target := ht.symm ▸ hq
  have hqsrc : Φ.symm q ∈ Metric.ball (0 : E) R := hsrc ▸ Φ.map_target hqΦ
  have hqeq : framedExpMap g p (Φ.symm q) = q := by
    rw [← hΦ]
    exact Φ.right_inv hqΦ
  refine ⟨?_, hdom _ hqsrc⟩
  have hn := norm_eq_riemannianEDist_framedExpMap g p hinj hloc hqsrc
  change ‖Φ.symm q‖ =
    (riemannianEDistOf g p (framedExpMap g p (Φ.symm q))).toReal at hn
  rwa [hqeq] at hn

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end
