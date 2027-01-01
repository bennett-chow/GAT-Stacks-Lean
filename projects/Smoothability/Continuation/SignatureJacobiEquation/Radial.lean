import Continuation.SignatureJacobiEquation.Acceleration
import Continuation.SignatureJacobiEquation.Germ

/-! The original radial exponential variation satisfies the actual Jacobi equation. -/
noncomputable section
open Bundle Filter Set Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open Exponential Geodesic Variation CovariantDerivativeAlong
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- The original exponential variation is a Jacobi field throughout its original
exponential domain, with the original covariant derivative and curvature sign. -/
theorem isJacobiAt_radialJacobiField
    (g : SmoothRiemannianMetric I M) (p : M) (x w : E) {t : ℝ}
    (ht : (show TangentSpace I p from t • x) ∈ expDomain g p) :
    IsJacobiAt g (radialCurve g p x) (radialJacobiField g p x w) t := by
  let f : ℝ × ℝ → M := fun q => expMap g p
    (show TangentSpace I p from q.2 • (x + q.1 • w))
  have hf : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ f (0, t) := by
    have hd : (show TangentSpace I p from t • (x + (0 : ℝ) • w)) ∈ expDomain g p := by
      simpa only [zero_smul, add_zero] using ht
    have hl : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞
        (fun q : ℝ × ℝ => q.2 • (x + q.1 • w)) ((0 : ℝ), t) :=
      contMDiffAt_iff_contDiffAt.mpr (by fun_prop)
    exact (contMDiffAt_expMap g p hd).comp ((0 : ℝ), t) hl
  have hzero : ∀ᶠ s in 𝓝 (0 : ℝ),
      covDerivAlong g (fun r => f (s, r)) (curveVelocity (fun r => f (s, r))) t = 0 := by
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let A : E ≃L[ℝ] TangentSpace I p := (tangentSpaceCastModel I p).symm
    have hc : Continuous (fun s : ℝ => A (t • (x + s • w))) := by fun_prop
    have hd : A (t • (x + (0 : ℝ) • w)) ∈ expDomain g p := by
      change (show TangentSpace I p from t • (x + (0 : ℝ) • w)) ∈ expDomain g p
      simpa only [zero_smul, add_zero] using ht
    filter_upwards [hc.continuousAt.preimage_mem_nhds ((expDomain_isOpen g p).mem_nhds hd)]
      with s hs
    exact covDerivAlong_radialCurve_velocity_eq_zero g p (x + s • w) hs
  have h := isJacobiAt_variationField_of_eventually_covDerivAlong_velocity_eq_zero g hf hzero
  apply h.congr_of_eventuallyEq
  filter_upwards with r
  apply TotalSpace.ext
  · simp only [f, radialCurve, zero_smul, add_zero]
  · exact heq_of_eq (radialJacobiField_eq g p x w r).symm

/-- The original equation holds at the initial time for every launch and variation vector. -/
theorem isJacobiAt_radialJacobiField_zero
    (g : SmoothRiemannianMetric I M) (p : M) (x w : E) :
    IsJacobiAt g (radialCurve g p x) (radialJacobiField g p x w) 0 :=
  isJacobiAt_radialJacobiField g p x w
    (by simpa only [zero_smul] using! zero_mem_expDomain g p)

/-- In particular, every original radial variation is Jacobi on a neighborhood
of the initial time, without a smallness hypothesis on its two initial vectors. -/
theorem radialJacobiField_eventually_isJacobiAt
    (g : SmoothRiemannianMetric I M) (p : M) (x w : E) :
    ∀ᶠ t in 𝓝 (0 : ℝ), IsJacobiAt g (radialCurve g p x) (radialJacobiField g p x w) t := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let A : E ≃L[ℝ] TangentSpace I p := (tangentSpaceCastModel I p).symm
  have hc : Continuous (fun t : ℝ => A (t • x)) := by fun_prop
  have hd : A ((0 : ℝ) • x) ∈ expDomain g p := by
    simpa only [zero_smul, map_zero] using zero_mem_expDomain g p
  filter_upwards [hc.continuousAt.preimage_mem_nhds ((expDomain_isOpen g p).mem_nhds hd)]
    with t ht
  exact isJacobiAt_radialJacobiField g p x w ht

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
