import Continuation.SignatureDeRhamLocal.Primitive
import Continuation.SignatureDeRhamComplex.Classes

/-! Vanishing of positive-degree native de Rham cohomology on a star-shaped chart open. -/
noncomputable section

open Bundle Set Function Filter TopologicalSpace CategoryTheory
open DifferentialGeometry DifferentialGeometry.DifferentialForm ContinuousAlternatingMap
open scoped Topology Manifold ContDiff Bundle

namespace IndexTheory.DeRham

section General

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]

/-- If every closed `(k+1)`-form is exact, the de Rham cohomology in degree `k+1` vanishes. -/
theorem subsingleton_deRhamCohomology_succ_of_exact {k : ℕ}
    (h : ∀ α : DifferentialForm I M (k + 1), exteriorDerivative α = 0 →
      ∃ β : DifferentialForm I M k, exteriorDerivative β = α) :
    Subsingleton (deRhamCohomology (IM := I) (M := M) (k + 1)) := by
  have hzero : ∀ a : deRhamCohomology (IM := I) (M := M) (k + 1), a = 0 := by
    intro a
    obtain ⟨α, rfl⟩ := closedFormToDeRham_surjective (I := I) (M := M) (k + 1) a
    rw [← map_zero (closedFormToDeRham (I := I) (M := M) (k + 1)), closedFormToDeRham_eq_iff]
    obtain ⟨β, hβ⟩ := h α.1 (LinearMap.mem_ker.mp α.2)
    exact ⟨β, by rw [hβ]; simp⟩
  exact ⟨fun a b => (hzero a).trans (hzero b).symm⟩

end General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem subsingleton_deRhamCohomology_succ_of_starConvex (U : Opens E) {c : E}
    (hc : StarConvex ℝ c (U : Set E)) (k : ℕ) :
    Subsingleton (deRhamCohomology (IM := 𝓘(ℝ, E)) (M := U) (k + 1)) :=
  subsingleton_deRhamCohomology_succ_of_exact fun α hα =>
    exists_exteriorDerivative_eq_of_starConvex U hc α hα

theorem isZero_deRhamCohomology_succ_of_starConvex (U : Opens E) {c : E}
    (hc : StarConvex ℝ c (U : Set E)) (k : ℕ) :
    Limits.IsZero (deRhamCohomology (IM := 𝓘(ℝ, E)) (M := U) (k + 1)) := by
  have := subsingleton_deRhamCohomology_succ_of_starConvex U hc k
  exact ModuleCat.isZero_of_subsingleton _

end IndexTheory.DeRham
