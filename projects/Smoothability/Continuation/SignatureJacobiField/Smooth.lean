import Continuation.SignatureJacobiField.Differential
import Continuation.DiracNormalDensity.PartialMFDeriv

/-! Smoothness of the actual original radial variation field on its full exponential domain. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open Exponential Variation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space (TangentBundle I M)]

theorem contMDiffAt_radialJacobiField
    (g : SmoothRiemannianMetric I M) (p : M) (x w : E) {t : ℝ}
    (ht : (show TangentSpace I p from t • x) ∈ expDomain g p) :
    ContMDiffAt 𝓘(ℝ, ℝ) I.tangent ∞
      (fun r => (⟨expMap g p (show TangentSpace I p from r • x),
        radialJacobiField g p x w r⟩ : TangentBundle I M)) t := by
  let f : ℝ → ℝ → M := fun r s =>
    expMap g p (show TangentSpace I p from r • (x + s • w))
  have hl : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞
      (fun q : ℝ × ℝ => q.1 • (x + q.2 • w)) :=
    contMDiff_fst.smul (contMDiff_const.add (contMDiff_snd.smul contMDiff_const))
  have hf : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞
      (Function.uncurry f) (t, 0) := by
    have hd : (show TangentSpace I p from t • (x + (0 : ℝ) • w)) ∈ expDomain g p := by
      simpa only [zero_smul, add_zero] using ht
    exact (contMDiffAt_expMap g p hd).comp (t, 0) hl.contMDiffAt
  have hunit : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)).tangent ∞
      (fun q : ℝ × ℝ => (⟨q.2, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) (t, 0) := by
    rw [contMDiffAt_totalSpace]
    exact ⟨contMDiffAt_snd, by simpa using contMDiffAt_const⟩
  have h := (hf.partial_mfderiv_apply hunit (by simp)).comp t
    (contMDiffAt_id.prodMk (contMDiffAt_const (c := (0 : ℝ))))
  change ContMDiffAt 𝓘(ℝ, ℝ) I.tangent ∞
    (fun r => (⟨f r 0, mfderiv 𝓘(ℝ, ℝ) I (f r) 0 (1 : ℝ)⟩ : TangentBundle I M)) t at h
  apply h.congr_of_eventuallyEq
  filter_upwards with r
  apply TotalSpace.ext
  · simp only [f, zero_smul, add_zero]
    rfl
  · exact heq_of_eq (radialJacobiField_eq g p x w r)

theorem contMDiffAt_radialJacobiField_zero
    (g : SmoothRiemannianMetric I M) (p : M) (x w : E) :
    ContMDiffAt 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t => (⟨radialCurve g p x t, radialJacobiField g p x w t⟩ : TangentBundle I M)) 0 :=
  contMDiffAt_radialJacobiField g p x w (t := 0)
    (by simpa only [zero_smul] using! zero_mem_expDomain g p)

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
