import IndexTheory.Index.RadialKernelDimension
import IndexTheory.Index.EquivariantRadiusPhaseChart
import IndexTheory.Index.FixedFiniteDimensionalModel

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.RadiusPhaseKernelDimension
open EquivariantRadiusPhaseChart EquivariantRadialRegularity RegularPhaseSlice
variable {A E F K H : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The actual radius-phase derivative has a finite kernel of dimension 2k−2.
Its own bounded right inverse supplies radial regularity; only the literal
phase-kernel finite dimension and its genuine index identity remain inputs. -/
theorem actual_kernel_model_data {f : A × E → F} (ℓ : E →L[ℂ] ℂ)
    (P : (A × E) →L[ℝ] K) (eK : K ≃ₗᵢ[ℝ] H) (c : ℝ) (x : A × E)
    (hf : DifferentiableAt ℝ f x)
    [FiniteDimensional ℝ ((fderiv ℝ f x).prod (phaseFunctional ℓ)).ker]
    (B : ((F × ℝ) × ℝ) →L[ℝ] A × E)
    (hB : (fderiv ℝ (radiusPhaseEquation f ℓ P c) x).comp B=ContinuousLinearMap.id ℝ _)
    (k : ℤ) (hk : (Module.finrank ℝ ((fderiv ℝ f x).prod (phaseFunctional ℓ)).ker : ℤ)=2*k-1) :
    FiniteDimensional ℝ (fderiv ℝ (radiusPhaseEquation f ℓ P c) x).ker ∧
      (Module.finrank ℝ (fderiv ℝ (radiusPhaseEquation f ℓ P c) x).ker : ℤ)=2*k-2 ∧ 1≤k := by
  rw [radiusPhaseEquation_fderiv ℓ P eK c hf] at hB ⊢
  exact RadialKernelDimension.combined_model_data _ _ B hB k hk

/-- Coordinate the genuine triple kernel in the boundary Euclidean model
specified by the same actual phase index. This does not replace its source norm. -/
theorem exists_actual_kernel_coordinates {f : A × E → F} (ℓ : E →L[ℂ] ℂ)
    (P : (A × E) →L[ℝ] K) (eK : K ≃ₗᵢ[ℝ] H) (c : ℝ) (x : A × E)
    (hf : DifferentiableAt ℝ f x)
    [FiniteDimensional ℝ ((fderiv ℝ f x).prod (phaseFunctional ℓ)).ker]
    (B : ((F × ℝ) × ℝ) →L[ℝ] A × E)
    (hB : (fderiv ℝ (radiusPhaseEquation f ℓ P c) x).comp B=ContinuousLinearMap.id ℝ _)
    (k : ℤ) (hk : (Module.finrank ℝ ((fderiv ℝ f x).prod (phaseFunctional ℓ)).ker : ℤ)=2*k-1) :
    Nonempty ((fderiv ℝ (radiusPhaseEquation f ℓ P c) x).ker ≃L[ℝ]
      EuclideanSpace ℝ (Fin (2*k-2).toNat)) ∧ 1≤k := by
  obtain ⟨hfinite,hd,hkpos⟩ := actual_kernel_model_data ℓ P eK c x hf B hB k hk
  let := hfinite
  refine ⟨⟨FixedFiniteDimensionalModel.coordinates (2*k-2).toNat ?_⟩,hkpos⟩
  rw [← hd,Int.toNat_natCast]

end IndexTheory.Index.RadiusPhaseKernelDimension
#lint- only unusedArguments simpNF synTaut
