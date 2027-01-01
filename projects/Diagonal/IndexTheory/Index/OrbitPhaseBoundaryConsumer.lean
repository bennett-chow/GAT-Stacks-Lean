import IndexTheory.Index.PhysicalPhaseKernelEquiv
import IndexTheory.Index.RadiusPhaseKernelDimension

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.OrbitPhaseBoundaryConsumer
open RegularPhaseSlice EquivariantRadiusPhaseChart EquivariantRadialRegularity
variable {A E F K H : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A genuine physical self-phase index supplies the common boundary model
for ANY actual positive phase. The actual equivariant equation gives orbit
tangency; the actual triple right inverse gives radial regularity. All carrier
identifications remain bounded linear maps on the original inherited norms. -/
theorem radius_model_from_physical_index (f : A × E → F) (x : A × E)
    (hf : DifferentiableAt ℝ f x) (hx : f x=0)
    (V : Circle →* F ≃ₗᵢ[ℝ] F)
    (heq : ∀ (z : Circle) (y : A × E), f (y.1,(z:ℂ) • y.2)=V z (f y))
    (ℓ : E →L[ℂ] ℂ) (hℓ : 0<(ℓ x.2).re)
    [FiniteDimensional ℝ ((fderiv ℝ f x).prod (phaseFunctional (innerSL ℂ x.2))).ker]
    (k : ℤ)
    (hk : (Module.finrank ℝ ((fderiv ℝ f x).prod (phaseFunctional (innerSL ℂ x.2))).ker : ℤ)=2*k-1)
    (P : (A × E) →L[ℝ] K) (eK : K ≃ₗᵢ[ℝ] H) (c : ℝ)
    (B : ((F × ℝ) × ℝ) →L[ℝ] A × E)
    (hB : (fderiv ℝ (radiusPhaseEquation f ℓ P c) x).comp B=ContinuousLinearMap.id ℝ _) :
    FiniteDimensional ℝ (fderiv ℝ (radiusPhaseEquation f ℓ P c) x).ker ∧
      (Module.finrank ℝ (fderiv ℝ (radiusPhaseEquation f ℓ P c) x).ker : ℤ)=2*k-2 ∧
      1≤k ∧ Nonempty ((fderiv ℝ (radiusPhaseEquation f ℓ P c) x).ker ≃L[ℝ]
        EuclideanSpace ℝ (Fin (2*k-2).toNat)) := by
  obtain ⟨hfinite,hindex⟩ := PhysicalPhaseKernelEquiv.equivariant_phase_dimension_transfer
    f x hf hx V heq ℓ hℓ k hk
  let := hfinite
  obtain ⟨htriple,hdim,hpos⟩ := RadiusPhaseKernelDimension.actual_kernel_model_data
    ℓ P eK c x hf B hB k hindex
  obtain ⟨hcoords,_⟩ := RadiusPhaseKernelDimension.exists_actual_kernel_coordinates
    ℓ P eK c x hf B hB k hindex
  exact ⟨htriple,hdim,hpos,hcoords⟩

end IndexTheory.Index.OrbitPhaseBoundaryConsumer
set_option pp.proofs true in
set_option pp.deepTerms true in
set_option pp.maxSteps 1000000 in
#check @IndexTheory.Index.OrbitPhaseBoundaryConsumer.radius_model_from_physical_index
#print axioms IndexTheory.Index.OrbitPhaseBoundaryConsumer.radius_model_from_physical_index
#lint- only unusedArguments simpNF synTaut
