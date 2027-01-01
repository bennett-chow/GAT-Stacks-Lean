import Continuation.SignatureJacobiField.Field

/-! Original-model smoothness and differential of the original exponential. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.Exponential
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space (TangentBundle I M)]

/-- Smoothness on the whole original exponential domain in the unchanged original model. -/
theorem contMDiffAt_expMap (g : SmoothRiemannianMetric I M) (p : M) {v : E}
    (hv : (show TangentSpace I p from v) ∈ expDomain g p) :
    ContMDiffAt 𝓘(ℝ, E) I ∞
      (fun u : E => expMap g p (show TangentSpace I p from u)) v := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let A : E ≃L[ℝ] TangentSpace I p := (tangentSpaceCastModel I p).symm
  have hd : A v ∈ expDomain g p := hv
  have hs := (expMap_contMDiffOn_domain g p (A v) hd).contMDiffAt
    ((expDomain_isOpen g p).mem_nhds hd)
  exact hs.comp v A.toContinuousLinearMap.contMDiff.contMDiffAt

/-- The differential along an affine line uses the original exponential map and model. -/
theorem mfderiv_expMap_add_smul (g : SmoothRiemannianMetric I M) (p : M)
    (x w : E) (s : ℝ)
    (hs : (show TangentSpace I p from x + s • w) ∈ expDomain g p) :
    mfderiv 𝓘(ℝ, ℝ) I
      (fun t : ℝ => expMap g p (show TangentSpace I p from x + t • w)) s (1 : ℝ) =
      mfderiv 𝓘(ℝ, E) I
        (fun v : E => expMap g p (show TangentSpace I p from v)) (x + s • w) w := by
  have he := (contMDiffAt_expMap g p hs).mdifferentiableAt (by simp)
  have hl : HasDerivAt (fun t : ℝ => x + t • w) w s := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id s).smul_const w).const_add x
  have hlM : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ => x + t • w) s
      ((ContinuousLinearMap.id ℝ ℝ).smulRight w) := hasMFDerivAt_iff_hasFDerivAt.mpr hl
  have h := he.hasMFDerivAt.comp s hlM
  have hh := congrArg (fun L : ℝ →L[ℝ] E => L (1 : ℝ)) h.mfderiv
  change mfderiv 𝓘(ℝ, ℝ) I
    (fun t : ℝ => expMap g p (show TangentSpace I p from x + t • w)) s (1 : ℝ) =
      mfderiv 𝓘(ℝ, E) I
        (fun v : E => expMap g p (show TangentSpace I p from v)) (x + s • w)
          (((ContinuousLinearMap.id ℝ ℝ).smulRight w) (1 : ℝ)) at hh
  simpa only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul]
    using hh

/-- The original exponential differential at zero is the identity in its original model. -/
theorem mfderiv_expMap_zero_apply (g : SmoothRiemannianMetric I M) (p : M) (w : E) :
    (mfderiv 𝓘(ℝ, E) I
      (fun v : E => expMap g p (show TangentSpace I p from v)) 0 w : E) = w := by
  have h := mfderiv_expMap_add_smul g p 0 w 0
    (by simpa only [zero_smul, add_zero] using! zero_mem_expDomain g p)
  have heq : (fun t : ℝ => expMap g p (show TangentSpace I p from (0 : E) + t • w)) =
      (fun t : ℝ => expMap g p (t • (show TangentSpace I p from w))) := by
    funext t
    exact congrArg (fun v : E => expMap g p (show TangentSpace I p from v)) (zero_add _)
  rw [heq] at h
  have hz : (0 : E) + (0 : ℝ) • w = 0 := by simp
  have hD : (mfderiv 𝓘(ℝ, E) I
      (fun u : E => expMap g p (show TangentSpace I p from u))
      ((0 : E) + (0 : ℝ) • w) : E →L[ℝ] E) =
        (mfderiv 𝓘(ℝ, E) I
          (fun u : E => expMap g p (show TangentSpace I p from u)) 0 : E →L[ℝ] E) := by
    rw [hz]
  have he := congrArg (fun L : E →L[ℝ] E => L w) hD
  exact he.symm.trans (h.symm.trans (Variation.radialCurve_velocity g p w))

end DifferentialGeometry.Geometry.Riemannian.Exponential
