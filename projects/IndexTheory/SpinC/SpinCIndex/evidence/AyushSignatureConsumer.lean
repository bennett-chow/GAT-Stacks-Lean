import IndexTheory.DeRham.DeRhamTheorem

/-!
Read-only consumer of Ayush's published de Rham, Hodge and signature interfaces.
The supplied-class comparison and the canonical real cohomology equivalence
are explicit inputs. This proves the exact assembly boundary without replacing
an integral fundamental class by an analytically selected one.
-/

noncomputable section
open Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm
open IndexTheory.Analysis IndexTheory.DeRham
open scoped Manifold ContDiff

namespace IndexTheory.SpinCIndex.AyushSignatureConsumer

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [CompactSpace M] [T2Space M]
  {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- A real carrier canonically equivalent to the existing smooth cohomology
is finite-dimensional, using the actual Hodge and de Rham producers. -/
theorem finiteDimensional_of_cohomology_equiv
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4)
    (Ψ : W ≃ₗ[ℝ] smoothSingularCohomology 𝓘(ℝ, Euclidean4) M 2) :
    FiniteDimensional ℝ W := by
  let := deRhamCohomology_two_finiteDimensional g o
  let := LinearEquiv.finiteDimensional (deRhamEquiv 𝓘(ℝ, Euclidean4) (M := M) 2)
  exact LinearEquiv.finiteDimensional Ψ.symm

/-- Multiplicativity and the supplied-class integration comparison identify
all pairings, not merely their signatures. -/
theorem cupPairing_deRhamEquiv
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4)
    (μ : smoothSingularHomology 𝓘(ℝ, Euclidean4) M 4)
    (hμ : IsDeRhamFundamentalClass g o μ)
    (a b : deRhamCohomology (IM := 𝓘(ℝ, Euclidean4)) (M := M) 2) :
    cupPairing μ (deRhamEquiv 𝓘(ℝ, Euclidean4) 2 a)
      (deRhamEquiv 𝓘(ℝ, Euclidean4) 2 b) = deRhamTwoFormPairing g o a b := by
  obtain ⟨α, rfl⟩ := closedFormToDeRham_surjective 2 a
  obtain ⟨β, rfl⟩ := closedFormToDeRham_surjective 2 b
  rw [deRhamEquiv_apply, deRhamEquiv_apply, cupPairing_apply,
    deRhamCupCompatible α β, hμ (closedWedge α β)]
  exact (deRhamTwoFormPairing_closed g o α β).symm

/-- The comparison also derives symmetry of the actual real pairing. -/
theorem compared_pairing_symmetric
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4)
    (μ : smoothSingularHomology 𝓘(ℝ, Euclidean4) M 4)
    (hμ : IsDeRhamFundamentalClass g o μ)
    (B : LinearMap.BilinForm ℝ W)
    (Ψ : W ≃ₗ[ℝ] smoothSingularCohomology 𝓘(ℝ, Euclidean4) M 2)
    (hB : ∀ a b, cupPairing μ (Ψ a) (Ψ b) = B a b) :
    ∀ a b, B a b = B b a := by
  let dr := deRhamEquiv 𝓘(ℝ, Euclidean4) (M := M) 2
  have hc (a b : smoothSingularCohomology 𝓘(ℝ, Euclidean4) M 2) :
      cupPairing μ a b = deRhamTwoFormPairing g o (dr.symm a) (dr.symm b) := by
    simpa only [dr, LinearEquiv.apply_symm_apply] using
      cupPairing_deRhamEquiv g o μ hμ (dr.symm a) (dr.symm b)
  intro a b
  rw [← hB a b, ← hB b a, hc, hc]
  exact deRhamTwoFormPairing_symm g o _ _

/-- The actual signature formula transfers through a specified pairing-preserving
comparison and the analytic property of the image of the supplied class. -/
theorem signature_eq_pontryagin_of_compared_pairing
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4)
    (μ : smoothSingularHomology 𝓘(ℝ, Euclidean4) M 4)
    (hμ : IsDeRhamFundamentalClass g o μ)
    (B : LinearMap.BilinForm ℝ W)
    (Ψ : W ≃ₗ[ℝ] smoothSingularCohomology 𝓘(ℝ, Euclidean4) M 2)
    (hB : ∀ a b, cupPairing μ (Ψ a) (Ψ b) = B a b) :
    FiniteDimensional ℝ W ∧ (∀ a b, B a b = B b a) ∧
      (((sigPos B.toQuadraticMap : ℤ) - (sigNeg B.toQuadraticMap : ℤ) : ℤ) : ℝ) =
        (1 / 3) * integralTopForm g o (pontryaginForm g o) := by
  refine ⟨finiteDimensional_of_cohomology_equiv g o Ψ,
    compared_pairing_symmetric g o μ hμ B Ψ hB, ?_⟩
  push_cast
  exact (sigPos_sub_sigNeg_eq_of_linearEquiv Ψ hB).trans
    (cupPairing_signature_eq_third_integral_pontryaginForm_of_isDeRhamFundamentalClass
      g o μ hμ)

#check @deRhamTheorem
#check @IsDeRhamFundamentalClass
#check @cupPairing_signature_eq_third_integral_pontryaginForm_of_isDeRhamFundamentalClass
#check @finiteDimensional_of_cohomology_equiv
#check @signature_eq_pontryagin_of_compared_pairing
#print axioms IndexTheory.DeRham.deRhamTheorem
#print axioms IndexTheory.deRhamCohomology_two_finiteDimensional
#print axioms IndexTheory.DeRham.cupPairing_signature_eq_third_integral_pontryaginForm_of_isDeRhamFundamentalClass
#check @cupPairing_deRhamEquiv
#check @compared_pairing_symmetric
#print axioms cupPairing_deRhamEquiv
#print axioms compared_pairing_symmetric
#print axioms finiteDimensional_of_cohomology_equiv
#print axioms signature_eq_pontryagin_of_compared_pairing

end IndexTheory.SpinCIndex.AyushSignatureConsumer
