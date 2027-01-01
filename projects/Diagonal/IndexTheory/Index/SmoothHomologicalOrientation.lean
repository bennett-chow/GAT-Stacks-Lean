import DifferentialGeometry.Topology.Homology.LocalOrientation
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.LocalOrientation
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.EuclideanLocalTop
import Mathlib.Tactic.Linter

/-!
# A smooth orientation gives a homological orientation by generators

Let `M` be a Hausdorff `C¹` manifold modelled on a finite-dimensional real normed space `E`,
with a tangent orientation field that is locally constant in the tangent-bundle
trivializations. Then `M` carries a family of local homology classes
`μ x ∈ H_n(M, M ∖ {x})`, `n = dim E`, such that:
- every `μ x` is a generator;
- the family is locally realized by relative classes over compact neighbourhoods.

This is the hypothesis of the pinned Hatcher-type compact-class theorem. It follows from the
pinned theorems `exists_locally_realized_family_of_tangent_orientation_locality` and
`integralLocalHomology_generator_of_orientation_coordinates`.
-/
noncomputable section
set_option autoImplicit false
namespace IndexTheory.Index.SmoothHomologicalOrientation
open Set Topology Bundle DifferentialGeometry.Topology
open scoped Manifold

/-- A tangent orientation field that is locally constant in the tangent trivializations. -/
def IsLocallyConstantOrientation {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
    (o : ∀ x : M, Orientation ℝ (TangentSpace 𝓘(ℝ, E) x) (Fin (Module.finrank ℝ E))) : Prop :=
  ∀ p : M, ∃ (U : Set M) (hUs : U ⊆ (chartAt E p).source),
    IsOpen U ∧ p ∈ U ∧ ∀ (x : M) (hx : x ∈ U),
      (Orientation.map _
        ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).continuousLinearEquivAt ℝ x
          (by simpa only [TangentBundle.trivializationAt_baseSet] using (hUs hx))).toLinearEquiv
        (o x)) =
        (Orientation.map _
        ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).continuousLinearEquivAt ℝ p
          (by simpa only [TangentBundle.trivializationAt_baseSet] using
            (mem_chart_source E p))).toLinearEquiv (o p))

/-- A locally constant tangent orientation gives a locally realized homological orientation
by generators. -/
theorem exists_homological_orientation {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) 1 M]
    (o : ∀ x : M, Orientation ℝ (TangentSpace 𝓘(ℝ, E) x) (Fin (Module.finrank ℝ E)))
    (ho : IsLocallyConstantOrientation o) :
    ∃ μ : ∀ x : M, integralLocalHomology (Module.finrank ℝ E) x,
      (∀ x, Function.Bijective (fun z : ℤ => z • μ x)) ∧
      ∀ x : M, ∃ L : Set M, IsCompact L ∧ x ∈ interior L ∧
        ∃ b : integralRelativeHomology (Module.finrank ℝ E) Lᶜ, ∀ y (hy : y ∈ L),
          integralRelativeHomologyMap (Module.finrank ℝ E) (ContinuousMap.id M)
            (show Lᶜ ⊆ ({y}ᶜ : Set M) from compl_subset_compl.mpr (singleton_subset_iff.mpr hy)) b = μ y := by
  let ω := (Module.finBasis ℝ E).orientation
  obtain ⟨c, hc⟩ := exists_integralLocalHomology_generator (0 : E)
  obtain ⟨μ, ⟨hmaps, hreal⟩, -⟩ := exists_locally_realized_family_of_tangent_orientation_locality o ω c ho
  exact ⟨μ, fun x => integralLocalHomology_generator_of_orientation_coordinates x x
    (mem_chart_source E x) (o x) ω c hc (μ x) (hmaps x x (mem_chart_source E x)), hreal⟩

end IndexTheory.Index.SmoothHomologicalOrientation
#lint- only unusedArguments simpNF checkType synTaut
