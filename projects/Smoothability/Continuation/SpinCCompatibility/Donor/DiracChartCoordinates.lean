import Continuation.SpinCCompatibility.Donor.ConnectionForm4
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable

/-! Selected donor declarations for the generic native H1 Dirac producer.
Exact revisions, source ranges and proof adaptations are in Evidence/donor-provenance.json. -/

noncomputable section
namespace DifferentialGeometry.Geometry.Connection
open Bundle Manifold Set
open scoped Manifold Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def chartESectionRepr (α : M) (σ : Π x : M, TangentSpace I x) (x : M) : E :=
  (trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ x (σ x)

lemma chartE_section_repr_eq_trivialization_snd
    (α : M) (σ : Π x : M, TangentSpace I x) {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    chartESectionRepr (I := I) α σ x =
      (trivializationAt E (TangentSpace I) α ⟨x, σ x⟩).2 := by
  classical
  unfold chartESectionRepr
  set T : Bundle.Trivialization E (π E (TangentSpace I : M → Type _)) :=
    trivializationAt E (TangentSpace I) α
  rw [T.apply_eq_prod_continuousLinearEquivAt ℝ x hx (σ x)]
  rw [show (x, (T.continuousLinearEquivAt ℝ x hx) (σ x)).2 =
        T.continuousLinearEquivAt ℝ x hx (σ x) from rfl]
  rw [show (T.continuousLinearEquivAt ℝ x hx (σ x) : E) =
          T.continuousLinearMapAt ℝ x (σ x) from
        congrFun (T.coe_continuousLinearEquivAt_eq (R := ℝ) hx) (σ x)]

variable (I) in
theorem contMDiffWithinAt_section_iff_chartE
    {k : ℕ∞} (α : M) (σ : Π x : M, TangentSpace I x) {u : Set M} {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    ContMDiffWithinAt I (I.prod 𝓘(ℝ, E)) k (T% σ) u x ↔
      ContMDiffWithinAt I 𝓘(ℝ, E) k (chartESectionRepr (I := I) α σ) u x := by
  classical
  have hiff :=
    Bundle.Trivialization.contMDiffWithinAt_section (𝕜 := ℝ) (IB := I)
      (n := (k : WithTop ℕ∞)) (s := σ) (a := u)
      (e := trivializationAt E (TangentSpace I) α) hx
  refine hiff.trans ?_
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine h.congr_of_eventuallyEq (f₁ := chartESectionRepr (I := I) α σ) ?_ ?_
    · filter_upwards
        [mem_nhdsWithin_of_mem_nhds
          ((trivializationAt E (TangentSpace I) α).open_baseSet.mem_nhds hx)] with y hy
      exact (chartE_section_repr_eq_trivialization_snd (I := I) α σ hy)
    · exact chartE_section_repr_eq_trivialization_snd (I := I) α σ hx
  · refine h.congr_of_eventuallyEq
        (f₁ := fun y => (trivializationAt E (TangentSpace I) α ⟨y, σ y⟩).2) ?_ ?_
    · filter_upwards
        [mem_nhdsWithin_of_mem_nhds
          ((trivializationAt E (TangentSpace I) α).open_baseSet.mem_nhds hx)] with y hy
      exact (chartE_section_repr_eq_trivialization_snd (I := I) α σ hy).symm
    · exact (chartE_section_repr_eq_trivialization_snd (I := I) α σ hx).symm

variable (I) in
theorem contMDiffAt_section_iff_chartE
    {k : ℕ∞} (α : M) (σ : Π x : M, TangentSpace I x) {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E)) k (T% σ) x ↔
      ContMDiffAt I 𝓘(ℝ, E) k (chartESectionRepr (I := I) α σ) x := by
  classical
  rw [← contMDiffWithinAt_univ, ← contMDiffWithinAt_univ]
  exact contMDiffWithinAt_section_iff_chartE I α σ hx

end DifferentialGeometry.Geometry.Connection
end
