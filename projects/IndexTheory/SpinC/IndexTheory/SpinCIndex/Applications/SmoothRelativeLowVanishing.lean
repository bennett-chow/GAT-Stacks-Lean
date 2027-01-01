import IndexTheory.SpinCIndex.Applications.RealProductPairLowVanishing
import IndexTheory.SpinCIndex.Applications.SmoothRealRelativeHomology

/-!
# Low-degree vanishings in the existing smooth relative cohomology

Actual real relative homology vanishing is transported through the proved
smooth/continuous comparison and the existing real universal-coefficient
isomorphism. The final product result uses exactly the open exterior where
the determinant curvature cocycle vanishes; no compact or connected base
is required.
-/
noncomputable section
open CategoryTheory TopologicalSpace
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.SmoothRelativeLowVanishing
open IndexTheory.DeRham SingularRealRelativeHomology SmoothRealRelativeHomology
open RealProductPairLowVanishing
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- A vanishing of the actual continuous quotient-chain homology transfers to the same smooth pair. -/
theorem homology_subsingleton_of_real (U : Opens M) (n : ℕ)
    (h : Subsingleton (relativeRealHomology n (U : Set M))) :
    Subsingleton (relHomology I M (U : Set M) n) := by
  have := h
  exact (smoothToRealRelativeHomology_bijective I U n).injective.subsingleton

/-- Existing relative real universal coefficients turn that homology vanishing into cohomology vanishing. -/
theorem cohomology_subsingleton_of_real (U : Opens M) (n : ℕ)
    (h : Subsingleton (relativeRealHomology n (U : Set M))) :
    Subsingleton (relCohomology I M (U : Set M) n) := by
  have := homology_subsingleton_of_real I U n h
  exact (relKroneckerPairingEquiv I M (U : Set M) n).injective.subsingleton

/-- The literal open exterior in the product chart. -/
def productExterior (M : Type) [TopologicalSpace M] : Opens (M × ℂ) :=
  ⟨{p | 2 < ‖p.2‖}, isOpen_lt continuous_const continuous_snd.norm⟩

/-- Actual smooth relative H⁰ and H¹ vanish on every admissible product chart,
including all disconnected and empty open chart overlaps. -/
theorem product_exterior_cohomology_zero_and_one :
    Subsingleton (relCohomology (I.prod 𝓘(ℝ, ℂ)) (M × ℂ)
      (productExterior M : Set (M × ℂ)) 0) ∧
    Subsingleton (relCohomology (I.prod 𝓘(ℝ, ℂ)) (M × ℂ)
      (productExterior M : Set (M × ℂ)) 1) := by
  have h := exterior_zero_and_one M
  exact ⟨cohomology_subsingleton_of_real (I.prod 𝓘(ℝ, ℂ)) (productExterior M) 0 h.1,
    cohomology_subsingleton_of_real (I.prod 𝓘(ℝ, ℂ)) (productExterior M) 1 h.2⟩

end IndexTheory.SpinCIndex.SmoothRelativeLowVanishing
