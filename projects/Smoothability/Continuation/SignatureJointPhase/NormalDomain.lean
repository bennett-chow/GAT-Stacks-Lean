import Continuation.DiracNormalPhase.Phase
import Mathlib.Geometry.Manifold.Diffeomorph

/-! Genuine normal domains from source-restricted exponential coordinate charts. -/
noncomputable section
open Bundle Set
open scoped Manifold ContDiff Topology
namespace TauCeti.Manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A smooth exponential chart with star-shaped source gives a genuine normal domain
in the original tangent space. Agreement with the exponential is needed only on the source;
the coordinate frame need not be orthonormal. -/
theorem isNormalDomain_image_of_exponential_chart (p : M)
    (Φ : OpenPartialHomeomorph F M) (L : F ≃L[ℝ] TangentSpace I p)
    (hzero : (0 : F) ∈ Φ.source) (hstar : StarConvex ℝ 0 Φ.source)
    (hΦ : ContMDiffOn 𝓘(ℝ, F) I ∞ Φ Φ.source)
    (hinv : ContMDiffOn I 𝓘(ℝ, F) ∞ Φ.symm Φ.target)
    (hdom : ∀ v ∈ Φ.source, L v ∈ expDomain I M p)
    (heq : ∀ v ∈ Φ.source, Φ v = riemannianExp I M p (L v)) :
    IsNormalDomain I M p (L '' Φ.source) := by
  let ψ : PartialDiffeomorph 𝓘(ℝ, F) I F M ∞ := {
    Φ with contMDiffOn_toFun := hΦ, contMDiffOn_invFun := hinv }
  let θ := L.symm.toDiffeomorph.toPartialDiffeomorph.trans ψ
  have hmem {v : TangentSpace I p} (hv : v ∈ L '' Φ.source) : L.symm v ∈ Φ.source := by
    obtain ⟨w, hw, rfl⟩ := hv
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hw
  refine ⟨L.toHomeomorph.isOpenMap _ Φ.open_source, ⟨0, hzero, map_zero L⟩,
    ?_, ?_, ?_, ?_⟩
  · have h := hstar.linear_image L.toLinearMap
    change StarConvex ℝ (L 0) (L '' Φ.source) at h
    simpa only [map_zero] using h
  · rintro _ ⟨v, hv, rfl⟩
    exact hdom v hv
  · rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ h
    exact congrArg L (Φ.injOn hv hw (by simpa only [← heq v hv, ← heq w hw] using h))
  · intro v
    refine ⟨θ, ⟨mem_univ _, hmem v.2⟩, ?_⟩
    intro w hw
    change riemannianExp I M p w = Φ (L.symm w)
    have hw' : L.symm w ∈ Φ.source := hw.2
    rw [heq _ hw', ContinuousLinearEquiv.apply_symm_apply]

end TauCeti.Manifold
