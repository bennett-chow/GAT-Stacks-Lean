import Continuation.SignatureDeRhamUnion.OpenUnion
import Continuation.SignatureDeRhamLocal.ChartOpen

/-! Integration on empty manifolds and convex model opens. -/
noncomputable section
open Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm Set TopologicalSpace
open scoped Manifold ContDiff
namespace IndexTheory.DeRham
universe u v w
section Empty

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type v} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {N : Type w} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [BoundarylessManifold I N]

theorem subsingleton_deRhamCohomology_of_isEmpty [IsEmpty N] (k : ℕ) :
    Subsingleton (deRhamCohomology (IM := I) (M := N) k) := by
  refine ⟨fun c d => ?_⟩
  obtain ⟨α, rfl⟩ := closedFormToDeRham_surjective (I := I) (M := N) k c
  obtain ⟨β, rfl⟩ := closedFormToDeRham_surjective (I := I) (M := N) k d
  congr 1
  exact Subtype.ext (ContMDiffSection.ext fun x => isEmptyElim x)

omit [IsManifold I ∞ N] [BoundarylessManifold I N] in
theorem subsingleton_smoothSingularCohomology_of_isEmpty [IsEmpty N] (k : ℕ) :
    Subsingleton (smoothSingularCohomology I N k) := by
  refine ⟨fun c d => ?_⟩
  obtain ⟨α, rfl⟩ := smoothCocycleClass_surjective (I := I) (M := N) k c
  obtain ⟨β, rfl⟩ := smoothCocycleClass_surjective (I := I) (M := N) k d
  congr 1
  exact Subtype.ext (funext fun σ => isEmptyElim (σ.1 ⟨0, zero_mem_stdSimplexAff k⟩))

/-- The empty manifold is de Rham: both cohomologies vanish. -/
theorem isDeRhamIso_of_isEmpty [IsEmpty N] : IsDeRhamIso I N := by
  intro k
  have := subsingleton_deRhamCohomology_of_isEmpty I (N := N) k
  have := subsingleton_smoothSingularCohomology_of_isEmpty I (N := N) k
  exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩

end Empty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem isDeRhamIso_of_convex (U : Opens E) (hU : Convex ℝ (U : Set E)) :
    IsDeRhamIso 𝓘(ℝ, E) U := by
  rcases (U : Set E).eq_empty_or_nonempty with h | ⟨c, hc⟩
  · have : IsEmpty U := ⟨fun p => (Set.eq_empty_iff_forall_notMem.mp h) p.1 p.2⟩
    exact isDeRhamIso_of_isEmpty 𝓘(ℝ, E)
  · exact fun k => deRhamHom_bijective_of_starConvex U (hU.starConvex hc) hc k


end IndexTheory.DeRham
