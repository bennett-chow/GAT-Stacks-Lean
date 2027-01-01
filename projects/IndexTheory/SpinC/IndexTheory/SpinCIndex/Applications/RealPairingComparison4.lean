import SpinCIndex.evidence.ProSignatureCarrierConsumer
import IndexTheory.Hodge.DeRhamTwoFormSignature

/-!
# Geometric consequences of a supplied real cohomology comparison

The comparison uses the actual scalar extension of the integral double-cap
pairing on the supplied class `u`. Its existence and naturality are not proved
here. Finite dimensionality, symmetry, nondegeneracy and signature transport
are consequences, rather than additional assumptions.

This module is independent of the Dirac operator and index formula.
-/

noncomputable section
open DifferentialGeometry DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff TensorProduct

namespace IndexTheory.SpinCIndex.Applications
open ProSignatureCarrierConsumer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- A full pairing comparison gives the geometric properties and signature of
the actual real scalar extension of the supplied integral intersection form.
No numerical signature identity is supplied as a hypothesis. -/
theorem realIntersection_geometry_of_deRham_comparison
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (u : DifferentialGeometry.Topology.integralSingularHomology 4 M)
    (Ψ : RealH2 M ≃ₗ[ℝ] deRhamCohomology (IM := I) (M := M) 2)
    (hΨ : ∀ a b, deRhamTwoFormPairing g o (Ψ a) (Ψ b) = realIntersection u a b) :
    FiniteDimensional ℝ (RealH2 M) ∧
      (∀ a b, realIntersection u a b = realIntersection u b a) ∧
      (realIntersection u).Nondegenerate ∧
      (integralSignature u : ℝ) =
        ((sigPos (LinearMap.BilinMap.toQuadraticMap (deRhamTwoFormPairing g o)) : ℝ) -
          (sigNeg (LinearMap.BilinMap.toQuadraticMap (deRhamTwoFormPairing g o)) : ℝ)) := by
  let : FiniteDimensional ℝ (deRhamCohomology (IM := I) (M := M) 2) :=
    deRhamCohomology_two_finiteDimensional g o
  refine ⟨FiniteDimensional.of_injective Ψ.toLinearMap Ψ.injective, ?_, ?_, ?_⟩
  · intro a b
    rw [← hΨ, ← hΨ]
    exact deRhamTwoFormPairing_symm g o _ _
  · constructor
    · intro a ha
      apply Ψ.injective
      rw [map_zero]
      apply (deRhamTwoFormPairing_nondegenerate g o).1 (Ψ a)
      intro b
      obtain ⟨b, rfl⟩ := Ψ.surjective b
      rw [hΨ]
      exact ha b
    · intro a ha
      apply Ψ.injective
      rw [map_zero]
      apply (deRhamTwoFormPairing_nondegenerate g o).2 (Ψ a)
      intro b
      obtain ⟨b, rfl⟩ := Ψ.surjective b
      rw [hΨ]
      exact ha b
  · let e : QuadraticMap.IsometryEquiv (realIntersection u).toQuadraticMap
        (LinearMap.BilinMap.toQuadraticMap (deRhamTwoFormPairing g o)) :=
      { toLinearEquiv := Ψ
        map_app' := fun a => hΨ a a }
    have hp := QuadraticMap.Equivalent.sigPos_eq ⟨e⟩
    have hn := QuadraticMap.Equivalent.sigNeg_eq ⟨e⟩
    dsimp only [integralSignature]
    push_cast
    rw [hp, hn]

end IndexTheory.SpinCIndex.Applications
