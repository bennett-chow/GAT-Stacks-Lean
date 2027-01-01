import IndexTheory.Index.SameGraphRetainedContract

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.SameWitnessWeightOneLink
open Set Metric Topology
open SplitSubmersionLevelSet EquivariantImplicitGraph EquivariantRadialLink
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Recovery on the SAME invariant ambient ball forces equivariance of the
SAME graph. No new IFT graph or new radii are selected. -/
theorem graph_equivariant
    (f : E → F) (D : E →L[ℝ] F) (R : F →L[ℝ] E)
    (hR : D.comp R=ContinuousLinearMap.id ℝ F)
    (U : Circle →* E ≃ₗᵢ[ℝ] E) (V : Circle →* F ≃ₗᵢ[ℝ] F)
    (heq : ∀ z x, f (U z x)=V z (f x))
    (hD : ∀ z x, D (U z x)=V z (D x))
    (hReq : ∀ z y, R (V z y)=U z (R y))
    (ε δ : ℝ) (φ : D.ker → E)
    (hval : ∀ v ∈ ball 0 ε, φ v ∈ ball 0 δ ∧ f (φ v)=0 ∧ kernelProjection D R hR (φ v)=v)
    (hrec : ∀ x ∈ ball 0 δ, f x=0 → φ (kernelProjection D R hR x)=x) :
    ∀ z (v : D.ker), v ∈ ball 0 ε →
      φ (kernelProjection D R hR (U z v))=U z (φ v) := by
  intro z v hv
  have hu : U z (φ v) ∈ ball 0 δ := by
    simpa only [mem_ball_zero_iff,(U z).norm_map] using (hval v hv).1
  have hf : f (U z (φ v))=0 := by rw [heq,(hval v hv).2.1,map_zero]
  have hp : kernelProjection D R hR (U z (φ v))=kernelProjection D R hR (U z v) := by
    rw [kernelProjection_equivariant D R hR U V hD hReq,(hval v hv).2.2,
      kernelProjection_equivariant D R hR U V hD hReq,kernelProjection_apply_ker]
  have h := hrec (U z (φ v)) hu hf
  rwa [hp] at h

variable {A W : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [NormedSpace ℝ W]

/-- Genuine equivariant sphere-link data recovered from the already selected
retained witness, preserving its φ, ε, δ, projection, and requested radius. -/
theorem same_witness_link
    {f : A × E → F} {s : Set (A × E)} {R : F →L[ℝ] A × E}
    {hR : (fderiv ℝ f 0).comp R=ContinuousLinearMap.id ℝ F}
    {U : Circle →* (A × E) ≃ₗᵢ[ℝ] (A × E)} {V : Circle →* F ≃ₗᵢ[ℝ] F}
    {heq : ∀ z x, f (U z x)=V z (f x)}
    {ε δ : ℝ} {φ : (fderiv ℝ f 0).ker → A × E}
    (hw : SameGraphRetainedContract.Witness (W := W) f s R hR U V heq ε δ φ)
    (hf : DifferentiableAt ℝ f 0) (hReq : ∀ z y, R (V z y)=U z (R y))
    (eK : W ≃ₗᵢ[ℝ] (fderiv ℝ f 0).ker)
    (hweight : ∀ (z : Circle) (v : W), (eK (z • v) : A × E)=U z (eK v))
    {r : ℝ} (hr : 0<r) (hrε : r<ε) :
    ∃ e : sphere (0 : W) 1 ≃ₜ radialLink f (kernelProjection (fderiv ℝ f 0) R hR) δ r,
      ∀ (z : Circle) (v : sphere (0 : W) 1), (e (z • v) : A × E)=U z (e v) := by
  have hv := fun v hv => (hw.2.2.1 v hv).2
  exact EquivariantExcisionGraph.weightOne_link_of_graph f (fderiv ℝ f 0) R hR U eK hweight
    hr hrε φ hw.1.continuousOn hv hw.2.2.2.1
    (graph_equivariant f (fderiv ℝ f 0) R hR U V heq
      (fderiv_equivariant_at_zero hf U V heq) hReq ε δ φ hv hw.2.2.2.1)

end IndexTheory.Index.SameWitnessWeightOneLink
#lint- only unusedArguments simpNF synTaut
