import IndexTheory.Index.OrbitPhaseKernelEquiv

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.PhysicalPhaseKernelEquiv
open RegularPhaseSlice
variable {A E F : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
/-- Positivity of any actual phase certifies positivity of the physical
spinor's own inner-product phase. Its nonzero condition is proved internally. -/
theorem self_phase_positive (x : A × E) (ℓ : E →L[ℂ] ℂ) (hℓ : 0<(ℓ x.2).re) :
    0<((innerSL ℂ x.2) x.2).re := by
  have hx : x.2≠0 := by
    intro hz
    rw [hz,map_zero] at hℓ
    exact lt_irrefl 0 hℓ
  exact (CirclePhaseSlice.mem_sliceSet_pairingFunctional
    (ContinuousLinearMap.id ℂ E) Function.injective_id hx).2

/-- The physical self-phase kernel and an arbitrary positive phase kernel are
bounded-linearly equivalent using the SAME actual circle orbit vector. -/
def positive_phase_kernel_equiv (T : (A × E) →L[ℝ] F) (x : A × E)
    (hT : T (orbitVector x)=0) (ℓ : E →L[ℂ] ℂ) (hℓ : 0<(ℓ x.2).re) :
    (T.prod (phaseFunctional (innerSL ℂ x.2))).ker ≃L[ℝ]
      (T.prod (phaseFunctional ℓ)).ker :=
  OrbitPhaseKernelEquiv.kernelEquiv T (phaseFunctional (innerSL ℂ x.2))
    (phaseFunctional ℓ) (orbitVector x) hT
    (by rw [phaseFunctional_orbitVector];exact ne_of_gt (self_phase_positive x ℓ hℓ))
    (by rw [phaseFunctional_orbitVector];exact ne_of_gt hℓ)

/-- The SAME finite physical self-phase dimension and index identity transfer
to an arbitrary Hahn--Banach positive phase. No new dimension is assumed. -/
theorem positive_phase_dimension_transfer (T : (A × E) →L[ℝ] F) (x : A × E)
    (hT : T (orbitVector x)=0) (ℓ : E →L[ℂ] ℂ) (hℓ : 0<(ℓ x.2).re)
    [FiniteDimensional ℝ (T.prod (phaseFunctional (innerSL ℂ x.2))).ker]
    (k : ℤ) (hk : (Module.finrank ℝ (T.prod (phaseFunctional (innerSL ℂ x.2))).ker : ℤ)=2*k-1) :
    FiniteDimensional ℝ (T.prod (phaseFunctional ℓ)).ker ∧
      (Module.finrank ℝ (T.prod (phaseFunctional ℓ)).ker : ℤ)=2*k-1 :=
  OrbitPhaseKernelEquiv.finite_dimension_transfer T (phaseFunctional (innerSL ℂ x.2))
    (phaseFunctional ℓ) (orbitVector x) hT
    (by rw [phaseFunctional_orbitVector];exact ne_of_gt (self_phase_positive x ℓ hℓ))
    (by rw [phaseFunctional_orbitVector];exact ne_of_gt hℓ) k hk

/-- At a genuine zero of the equivariant recentered equation, orbit tangency
is differentiated from the actual action and is not an additional premise. -/
theorem equivariant_phase_dimension_transfer (f : A × E → F) (x : A × E)
    (hf : DifferentiableAt ℝ f x) (hx : f x=0)
    (V : Circle →* F ≃ₗᵢ[ℝ] F)
    (heq : ∀ (z : Circle) (y : A × E), f (y.1,(z:ℂ) • y.2)=V z (f y))
    (ℓ : E →L[ℂ] ℂ) (hℓ : 0<(ℓ x.2).re)
    [FiniteDimensional ℝ ((fderiv ℝ f x).prod (phaseFunctional (innerSL ℂ x.2))).ker]
    (k : ℤ)
    (hk : (Module.finrank ℝ ((fderiv ℝ f x).prod (phaseFunctional (innerSL ℂ x.2))).ker : ℤ)=2*k-1) :
    FiniteDimensional ℝ ((fderiv ℝ f x).prod (phaseFunctional ℓ)).ker ∧
      (Module.finrank ℝ ((fderiv ℝ f x).prod (phaseFunctional ℓ)).ker : ℤ)=2*k-1 :=
  positive_phase_dimension_transfer (fderiv ℝ f x) x
    (orbitVector_mem_derivative_kernel hf hx V heq) ℓ hℓ k hk

end IndexTheory.Index.PhysicalPhaseKernelEquiv
#lint- only unusedArguments simpNF synTaut
