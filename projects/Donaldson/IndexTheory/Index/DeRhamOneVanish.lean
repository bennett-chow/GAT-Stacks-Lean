import IndexTheory.DeRham.DeRhamTheorem
import IndexTheory.DeRham.SmoothSingularHomology
import IndexTheory.DeRham.SmoothContinuousComparison
import IndexTheory.Index.SingularHomologyOneReal
import Mathlib.Tactic.Linter

/-!
# L1: the first de Rham cohomology of a compact simply connected manifold vanishes

For a compact, Hausdorff, boundaryless smooth manifold `M` modelled on a finite-dimensional real
space, with `M` simply connected, `H¹_dR(M) = 0`. The chain:
- `IndexTheory.DeRham.deRhamEquiv`: `H¹_dR(M) ≃ₗ[ℝ]` smooth singular cohomology `H¹`;
- `IndexTheory.DeRham.kroneckerPairingEquiv`: smooth singular `H¹ ≃ₗ[ℝ]` the dual of smooth
  singular `H₁`;
- `IndexTheory.DeRham.smoothToSingularHomologyMap_bijective_of_compactSpace`: smooth singular `H₁`
  maps injectively into Mathlib's singular `H₁(M; ULift ℝ)`;
- `SingularHomologyOneReal.singularHomology_one_ulift_subsingleton`: that `H₁` vanishes for simply
  connected `M` (DG's `fieldSingularHomology_one_subsingleton`, transported along `ULift ℝ ≅ ℝ`).

This is lemma L1 of the route to `SixInputsVanish.AllH1VanishInput` through Ayush's Hodge theory
(`the project notes`).
-/
noncomputable section
set_option synthInstance.maxHeartbeats 400000
namespace IndexTheory.Index.DeRhamOneVanish

open CategoryTheory AlgebraicTopology
open scoped Manifold ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Smooth singular `H₁` of a compact simply connected manifold vanishes. -/
theorem smoothSingularHomology_one_subsingleton [CompactSpace M] [SimplyConnectedSpace M] :
    Subsingleton (IndexTheory.DeRham.smoothSingularHomology I M 1) :=
  @Function.Injective.subsingleton _ _ _
    (IndexTheory.DeRham.smoothToSingularHomologyMap_bijective_of_compactSpace I 1).injective
    (SingularHomologyOneReal.singularHomology_one_ulift_subsingleton M)

/-- **L1.** The first de Rham cohomology of a compact simply connected manifold vanishes. -/
theorem deRhamCohomology_one_subsingleton [CompactSpace M] [T2Space M] [SimplyConnectedSpace M] :
    Subsingleton (DifferentialGeometry.DifferentialForm.deRhamCohomology (IM := I) (M := M) 1) := by
  have := smoothSingularHomology_one_subsingleton I (M := M)
  have : Subsingleton (Module.Dual ℝ (IndexTheory.DeRham.smoothSingularHomology I M 1)) :=
    ⟨fun f g => LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
  exact ((IndexTheory.DeRham.deRhamEquiv I 1).trans
    (IndexTheory.DeRham.kroneckerPairingEquiv I M 1)).injective.subsingleton

/-- **L1**, pointwise: every first de Rham class of a compact simply connected manifold is zero. -/
theorem deRhamCohomology_one_eq_zero [CompactSpace M] [T2Space M] [SimplyConnectedSpace M]
    (x : DifferentialGeometry.DifferentialForm.deRhamCohomology (IM := I) (M := M) 1) : x = 0 :=
  have := deRhamCohomology_one_subsingleton I (M := M)
  Subsingleton.elim x 0

end IndexTheory.Index.DeRhamOneVanish
#lint- only unusedArguments simpNF checkType synTaut
