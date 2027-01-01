import IndexTheory.DeRham.DeRhamTheorem
import IndexTheory.Hodge.DeRhamTwoFormSignature

/-! # The finite-dimensional smooth singular middle pairing

The de Rham isomorphism transfers the finite-dimensionality of degree-two cohomology and the
perfect integrated wedge pairing to smooth singular cohomology. The pairing is the actual cup
product evaluated on the supplied homology class; its only comparison assumption is that this
class has the analytic fundamental-class property.
-/

noncomputable section

open Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

section FiniteDimension

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type u} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]

omit [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M] in
private theorem closedWedge_comm
    (α β : (exteriorDerivativeLinearMap (IM := I) (M := M) 2).ker) :
    closedWedge α β = closedWedge β α := by
  apply Subtype.ext
  have he : Fin.finAddCongr (m := 2) (n := 2) = Equiv.refl (Fin 4) := by
    ext i
    rfl
  dsimp only [closedWedge]
  have hsign : (-1 : ℝ) ^ (2 * 2) = 1 := by norm_num
  simpa only [hsign, one_smul, he, reindex_refl] using
    wedge_comm (α : DifferentialForm I M 2) (β : DifferentialForm I M 2)

/-- The degree-two smooth singular cup product is commutative on compact manifolds. -/
theorem smoothCohomologyCupTwoTwo_comm
    (a b : smoothSingularCohomology I M 2) :
    smoothCohomologyCupTwoTwo a b = smoothCohomologyCupTwoTwo b a := by
  obtain ⟨a, rfl⟩ := (deRhamTheorem I 2).surjective a
  obtain ⟨b, rfl⟩ := (deRhamTheorem I 2).surjective b
  obtain ⟨α, rfl⟩ := closedFormToDeRham_surjective 2 a
  obtain ⟨β, rfl⟩ := closedFormToDeRham_surjective 2 b
  rw [deRhamCupCompatible α β, deRhamCupCompatible β α, closedWedge_comm]

/-- Evaluation of the degree-two cup product on any homology class is symmetric. -/
theorem cupPairing_symm (μ : smoothSingularHomology I M 4)
    (a b : smoothSingularCohomology I M 2) : cupPairing μ a b = cupPairing μ b a := by
  rw [cupPairing_apply, cupPairing_apply, smoothCohomologyCupTwoTwo_comm a b]

/-- Smooth singular degree-two cohomology of a compact oriented four-manifold is
finite-dimensional. -/
theorem smoothSingularCohomology_two_finiteDimensional
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) :
    FiniteDimensional ℝ (smoothSingularCohomology I M 2) := by
  let := deRhamCohomology_two_finiteDimensional g o
  exact (deRhamEquiv I 2).finiteDimensional

/-- Smooth singular degree-two homology of a compact oriented four-manifold is
finite-dimensional. -/
theorem smoothSingularHomology_two_finiteDimensional
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) :
    FiniteDimensional ℝ (smoothSingularHomology I M 2) := by
  let := smoothSingularCohomology_two_finiteDimensional g o
  have hdual := (kroneckerPairingEquiv I M 2).finiteDimensional
  exact (Module.finite_dual_iff ℝ).mp hdual

end FiniteDimension

section Pairing

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [CompactSpace M] [T2Space M]
  (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
  (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4)
  {μ : smoothSingularHomology 𝓘(ℝ, Euclidean4) M 4}
  (hμ : IsDeRhamFundamentalClass g o μ)

include hμ

/-- The de Rham isomorphism carries the integrated wedge pairing to the cup-product pairing
against a class with the integration property. -/
theorem cupPairing_deRhamEquiv
    (a b : deRhamCohomology (IM := 𝓘(ℝ, Euclidean4)) (M := M) 2) :
    cupPairing μ (deRhamEquiv 𝓘(ℝ, Euclidean4) 2 a)
      (deRhamEquiv 𝓘(ℝ, Euclidean4) 2 b) = deRhamTwoFormPairing g o a b := by
  obtain ⟨α, rfl⟩ := closedFormToDeRham_surjective 2 a
  obtain ⟨β, rfl⟩ := closedFormToDeRham_surjective 2 b
  rw [deRhamEquiv_apply, deRhamEquiv_apply, cupPairing_apply, deRhamCupCompatible α β,
    hμ (closedWedge α β)]
  exact (deRhamTwoFormPairing_closed g o α β).symm

/-- The smooth singular middle cup-product pairing against a class with the integration
property is nondegenerate. -/
theorem cupPairing_nondegenerate : (cupPairing μ).Nondegenerate := by
  constructor
  · intro a ha
    obtain ⟨a, rfl⟩ := (deRhamEquiv 𝓘(ℝ, Euclidean4) 2).surjective a
    have hzero : a = 0 := (deRhamTwoFormPairing_nondegenerate g o).1 a fun b => by
      rw [← cupPairing_deRhamEquiv g o hμ]
      exact ha _
    rw [hzero, map_zero]
  · intro a ha
    obtain ⟨a, rfl⟩ := (deRhamEquiv 𝓘(ℝ, Euclidean4) 2).surjective a
    have hzero : a = 0 := (deRhamTwoFormPairing_nondegenerate g o).2 a fun b => by
      rw [← cupPairing_deRhamEquiv g o hμ]
      exact ha _
    rw [hzero, map_zero]

/-- The middle cup-product pairing identifies smooth singular cohomology with its dual. -/
def cupPairingDualEquiv :
    smoothSingularCohomology 𝓘(ℝ, Euclidean4) M 2 ≃ₗ[ℝ]
      Module.Dual ℝ (smoothSingularCohomology 𝓘(ℝ, Euclidean4) M 2) := by
  letI := smoothSingularCohomology_two_finiteDimensional g o
  have hinj : Function.Injective (cupPairing μ) :=
    LinearMap.ker_eq_bot.mp
      (LinearMap.separatingLeft_iff_ker_eq_bot.mp (cupPairing_nondegenerate g o hμ).1)
  exact LinearEquiv.ofBijective (cupPairing μ) ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp hinj⟩

@[simp]
theorem cupPairingDualEquiv_apply
    (a b : smoothSingularCohomology 𝓘(ℝ, Euclidean4) M 2) :
    cupPairingDualEquiv g o hμ a b = cupPairing μ a b := rfl

end Pairing

end IndexTheory.DeRham
