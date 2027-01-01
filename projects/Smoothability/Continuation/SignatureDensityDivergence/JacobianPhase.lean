import Continuation.SignatureDensityDivergence.NormalizedDivergence
import Continuation.SignatureNormalDensity.All
import Continuation.DiracRadialDensity.PhaseRadial

/-! The original normal Jacobian and the same metric's normal-domain phase. -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Integral.Measure
open TauCeti.Manifold Smoothability
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The established normal-domain phase has the original metric energy value
on the original exponential map. This is an equality of the actual objects. -/
theorem normalPhase_expMap (g : SmoothRiemannianMetric I M) (p : M)
    (U : Set (TangentSpace I p)) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    IsNormalDomain I M p U → ∀ v ∈ U,
      normalPhase p U (expMap g p v) = (1 / 2 : ℝ) * g.inner p v v := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  intro hU v hv
  rw [expMap_eq_riemannianExp, normalPhase_riemannianExp hU hv,
    ← real_inner_self_eq_norm_sq]
  rfl

/-- On a positive ball the actual original normal Jacobian satisfies the radial
Laplacian equation for the same metric's normal-domain phase. The original
center normalization, exponential and model norm are unchanged. -/
theorem exists_normalJacobian_radial_phase_equation
    (g : SmoothRiemannianMetric I M) (p : M) (U : Set (TangentSpace I p)) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    IsNormalDomain I M p U → ∃ r > 0, ∀ v : E, ‖v‖ < r →
      fderiv ℝ (normalJacobian g p) v v =
        (laplaceBeltrami I (normalPhase p U) (expMap g p v) -
          (Module.finrank ℝ E : ℝ)) * normalJacobian g p v := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  intro hU
  let A : E ≃L[ℝ] TangentSpace I p := (tangentSpaceCastModel I p).symm
  have hpre : A ⁻¹' U ∈ 𝓝 (0 : E) := by
    apply A.continuous.continuousAt.preimage_mem_nhds
    rw [map_zero]
    exact hU.isOpen.mem_nhds hU.zero_mem
  obtain ⟨s, hs, hsmall⟩ := Metric.mem_nhds_iff.mp hpre
  let r := min s (expMapC2Radius g p)
  have hr : 0 < r := lt_min hs (expMapC2Radius_pos g p)
  let Φ := (expMapDiffeo g p).toOpenPartialHomeomorph.restrOpen
    (Metric.ball (0 : E) r) Metric.isOpen_ball
  have hsource : Φ.source = (expMapDiffeo g p).source ∩ Metric.ball (0 : E) r := rfl
  have hΦ : ContMDiffOn 𝓘(ℝ, E) I 2 Φ Φ.source :=
    ((expMapDiffeo_contMDiffOn_ball g p).of_le (by simp)).mono
      (fun w hw => Metric.ball_subset_ball (min_le_right _ _) hw.2)
  have hinv : ContMDiffOn I 𝓘(ℝ, E) 1 Φ.symm Φ.target :=
    (expMapDiffeo g p).contMDiffOn_invFun.mono (fun y hy => hy.1)
  have hm (w : E) (hw : w ∈ Φ.source) : A w ∈ U :=
    hsmall (Metric.ball_subset_ball (min_le_left _ _) hw.2)
  have he (w : E) (hw : w ∈ Φ.source) : Φ w = riemannianExp I M p (A w) := by
    exact (expMapDiffeo_apply_eq g p hw.1).trans
      (congrFun (expMap_eq_riemannianExp g p) (A w))
  have hY (w : E) (hw : w ∈ Φ.source) :
      mgradient I (normalPhase p U) (Φ w) = mfderiv 𝓘(ℝ, E) I Φ w w :=
    mgradient_normalPhase_eq_mfderiv hU Φ A hm he hw
  refine ⟨r, hr, fun v hv => ?_⟩
  have hvΦ : v ∈ Φ.source :=
    ⟨mem_expMapDiffeo_source_of_norm_lt_radius g p
      (lt_of_lt_of_le hv (min_le_right _ _)),
      by simpa only [Metric.mem_ball, dist_zero_right] using hv⟩
  have h := fderiv_normalizedParamDensity_radial g Φ hΦ hinv
    (mgradient I (normalPhase p U)) hY hvΦ
  change fderiv ℝ (normalJacobian g p) v v =
    (divergence I (mgradient I (normalPhase p U)) (Φ v) -
      (Module.finrank ℝ E : ℝ)) * normalJacobian g p v at h
  rw [← laplaceBeltrami_def] at h
  have hp : Φ v = expMap g p v := expMapDiffeo_apply_eq g p hvΦ.1
  rw [hp] at h
  exact h

/-- The radial Jacobian derivative at time one is an unrestricted derivative,
derived from the actual smooth Jacobian and its radial phase equation. -/
theorem exists_hasDerivAt_normalJacobian_radial_one
    (g : SmoothRiemannianMetric I M) (p : M) (U : Set (TangentSpace I p)) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    IsNormalDomain I M p U → ∃ r > 0, ∀ v : E, ‖v‖ < r →
      HasDerivAt (fun t : ℝ => normalJacobian g p (t • v))
        ((laplaceBeltrami I (normalPhase p U) (expMap g p v) -
          (Module.finrank ℝ E : ℝ)) * normalJacobian g p v) 1 := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  intro hU
  obtain ⟨r, hr, h⟩ := exists_normalJacobian_radial_phase_equation g p U hU
  refine ⟨min r (expMapC2Radius g p), lt_min hr (expMapC2Radius_pos g p), fun v hv => ?_⟩
  have hvE : v ∈ Metric.ball (0 : E) (expMapC2Radius g p) :=
    by simpa only [Metric.mem_ball, dist_zero_right] using
      lt_of_lt_of_le hv (min_le_right r (expMapC2Radius g p))
  have hd := ((contDiffOn_normalJacobian g p).contDiffAt
    (Metric.isOpen_ball.mem_nhds hvE)).differentiableAt (by simp)
  have hl : HasDerivAt (fun t : ℝ => t • v) v 1 := by
    have hl := (hasDerivAt_id (1 : ℝ)).smul_const v
    rw [one_smul] at hl
    exact hl
  have hd1 : DifferentiableAt ℝ (normalJacobian g p) ((1 : ℝ) • v) := by
    rw [one_smul]
    exact hd
  have hc := hd1.hasFDerivAt.comp_hasDerivAt 1 hl
  rw [one_smul, h v (lt_of_lt_of_le hv (min_le_left _ _))] at hc
  exact hc

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
