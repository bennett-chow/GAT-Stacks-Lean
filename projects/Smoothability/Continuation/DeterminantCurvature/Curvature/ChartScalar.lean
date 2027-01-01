import Continuation.SpinCCompatibility.Donor.DiracChartCoordinates
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! Selected original DG curvature declarations.
Fixed source: 7db0890ae8b8a4803caf7d81b52bf70c072591c5.
Exact original ranges and adaptations are recorded in Evidence/donor-provenance.json. -/


noncomputable section

open Bundle Manifold Set
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry
namespace Geometry
namespace Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable (I) in
omit [FiniteDimensional ℝ E] in
theorem mdifferentiableWithinAt_section_iff_chartE
    (α : M) (σ : Π x : M, TangentSpace I x) {u : Set M} {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    MDiffAt[u] (T% σ) x ↔ MDiffAt[u] (chartESectionRepr (I := I) α σ) x := by
  classical
  have hiff :=
    Bundle.Trivialization.mdifferentiableWithinAt_section_iff (𝕜 := ℝ) I (u := u)
      (e := trivializationAt E (TangentSpace I) α) σ hx
  refine hiff.trans ?_
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine h.congr_of_eventuallyEq (f₁ := chartESectionRepr (I := I) α σ) ?_ ?_
    · filter_upwards
        [mem_nhdsWithin_of_mem_nhds
          ((trivializationAt E (TangentSpace I) α).open_baseSet.mem_nhds hx)] with y hy
      exact chartE_section_repr_eq_trivialization_snd (I := I) α σ hy
    · exact chartE_section_repr_eq_trivialization_snd (I := I) α σ hx
  · refine h.congr_of_eventuallyEq
        (f₁ := fun y => (trivializationAt E (TangentSpace I) α ⟨y, σ y⟩).2) ?_ ?_
    · filter_upwards
        [mem_nhdsWithin_of_mem_nhds
          ((trivializationAt E (TangentSpace I) α).open_baseSet.mem_nhds hx)] with y hy
      exact (chartE_section_repr_eq_trivialization_snd (I := I) α σ hy).symm
    · exact (chartE_section_repr_eq_trivialization_snd (I := I) α σ hx).symm

variable (I) in
omit [FiniteDimensional ℝ E] in
theorem mdifferentiableAt_section_iff_chartE
    (α : M) (σ : Π x : M, TangentSpace I x) {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    MDiffAt (T% σ) x ↔ MDiffAt (chartESectionRepr (I := I) α σ) x := by
  classical
  rw [← mdifferentiableWithinAt_univ, ← mdifferentiableWithinAt_univ]
  exact mdifferentiableWithinAt_section_iff_chartE I α σ hx

omit [FiniteDimensional ℝ E] in
private lemma mdifferentiableAt_iff_pullback_of_mem_source
    (α : M) (f : M → E) {x : M} (hx : x ∈ (chartAt H α).source) :
    MDiffAt f x ↔
      MDiffAt[range I] (f ∘ (extChartAt I α).symm) (extChartAt I α x) :=
  mdifferentiableAt_iff_source_of_mem_source (x := α) (x' := x) hx

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma mdifferentiableWithinAt_range_iff_differentiableAt_of_interior
    {α : M} {f : E → E} {y : E}
    (hy_int : y ∈ interior ((extChartAt I α).target : Set E)) :
    MDifferentiableWithinAt 𝓘(ℝ, E) 𝓘(ℝ, E) f (range I) y ↔ DifferentiableAt ℝ f y := by
  classical
  have htgt : (extChartAt I α).target ⊆ range I := extChartAt_target_subset_range α
  have hint_open : IsOpen (interior ((extChartAt I α).target : Set E)) := isOpen_interior
  have hrange_nhds : range I ∈ 𝓝 y :=
    Filter.mem_of_superset (hint_open.mem_nhds hy_int)
      (interior_subset.trans htgt)
  rw [mdifferentiableWithinAt_iff_differentiableWithinAt]
  exact ⟨fun h => h.differentiableAt hrange_nhds, fun h => h.differentiableWithinAt⟩

variable (I) in
omit [FiniteDimensional ℝ E] in
theorem mdifferentiableAt_section_iff_chartE_fderiv
    (α : M) (σ : Π x : M, TangentSpace I x) {x : M}
    (hx_source : x ∈ (chartAt H α).source)
    (hx_base : x ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (hx_int : extChartAt I α x ∈ interior ((extChartAt I α).target : Set E)) :
    MDiffAt (T% σ) x ↔
      DifferentiableAt ℝ
        (chartESectionRepr (I := I) α σ ∘ (extChartAt I α).symm)
        (extChartAt I α x) := by
  classical
  rw [mdifferentiableAt_section_iff_chartE I α σ hx_base]
  rw [mdifferentiableAt_iff_pullback_of_mem_source α
      (chartESectionRepr (I := I) α σ) hx_source]
  exact mdifferentiableWithinAt_range_iff_differentiableAt_of_interior (α := α) hx_int


variable (I) in
abbrev trivToE (α x : M) : TangentSpace I x →L[ℝ] E :=
  (trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ x


variable (I) in
omit [FiniteDimensional ℝ E] in
theorem mfderiv_scalar_eq_chart_fderiv
    (α : M) (f : M → ℝ) {x : M}
    (hx_source : x ∈ (chartAt H α).source)
    (hx_int : extChartAt I α x ∈ interior ((extChartAt I α).target : Set E))
    (hf : MDiffAt f x)
    (v : TangentSpace I x) :
    mvfderiv (I := I) f x v =
      fderiv ℝ (f ∘ (extChartAt I α).symm) (extChartAt I α x)
        (trivToE (I := I) α x v) := by
  classical
  rw [mvfderiv, ContinuousLinearMap.comp_apply]
  set φ := extChartAt I α
  set g : E → ℝ := f ∘ φ.symm
  have hf_eqOn : ∀ y, y ∈ φ.source → f y = g (φ y) := by
    intro y hy
    change f y = f (φ.symm (φ y))
    rw [φ.left_inv hy]
  have hsrc_extChart : x ∈ φ.source := by
    rw [extChartAt_source]; exact hx_source
  have hsrc_nhds : φ.source ∈ 𝓝 x := extChartAt_source_mem_nhds' (I := I) hsrc_extChart
  have hev : f =ᶠ[𝓝 x] g ∘ φ := by
    filter_upwards [hsrc_nhds] with y hy
    exact hf_eqOn y hy
  have hmfderiv_eq :
      mfderiv I 𝓘(ℝ) f x = mfderiv I 𝓘(ℝ) (g ∘ φ) x :=
    Filter.EventuallyEq.mfderiv_eq hev
  have hφ_mdiff : MDiffAt φ x := mdifferentiableAt_extChartAt (I := I) (x := α) hx_source
  have hxφ_target : φ x ∈ φ.target := φ.map_source hsrc_extChart
  have hxφ_inv : φ.symm (φ x) = x := φ.left_inv hsrc_extChart
  have hsymm_within :
      MDifferentiableWithinAt 𝓘(ℝ, E) I φ.symm (range I) (φ x) :=
    mdifferentiableWithinAt_extChartAt_symm (I := I) (x := α) hxφ_target
  have hrange_nhds : range I ∈ 𝓝 (φ x) := by
    have hint_open : IsOpen (interior ((extChartAt I α).target : Set E)) := isOpen_interior
    exact Filter.mem_of_superset
      (Filter.mem_of_superset (hint_open.mem_nhds hx_int) interior_subset)
      (extChartAt_target_subset_range α)
  have hg_within :
      MDifferentiableWithinAt 𝓘(ℝ, E) 𝓘(ℝ) g (range I) (φ x) :=
    MDifferentiableAt.comp_mdifferentiableWithinAt_of_eq
      (I' := I) (I'' := 𝓘(ℝ)) (g := f) (f := φ.symm)
      (s := range I) (x := φ x) (y := x)
      hf hsymm_within hxφ_inv
  have hg_at : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) g (φ x) :=
    hg_within.mdifferentiableAt hrange_nhds
  have hchain :
      mfderiv I 𝓘(ℝ) (g ∘ φ) x =
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ) g (φ x)).comp (mfderiv I 𝓘(ℝ, E) φ x) :=
    mfderiv_comp x hg_at hφ_mdiff
  have hg_diff : DifferentiableAt ℝ g (φ x) :=
    hg_at.differentiableAt
  have hmf_to_fderiv :
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ) g (φ x) = fderiv ℝ g (φ x) :=
    mfderiv_eq_fderiv (𝕜 := ℝ) (E := E) (E' := ℝ) (f := g) (x := φ x)
  have htriv_eq :
      mfderiv I 𝓘(ℝ, E) (extChartAt I α) x =
        (trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ x :=
    (TangentBundle.continuousLinearMapAt_trivializationAt (𝕜 := ℝ) (I := I)
      (x₀ := α) (x := x) hx_source).symm
  rw [hmfderiv_eq, hchain, hmf_to_fderiv]
  change (fderiv ℝ g (φ x))
        ((mfderiv I 𝓘(ℝ, E) (extChartAt I α) x) v) =
      fderiv ℝ g (φ x)
        ((trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ x v)
  rw [htriv_eq]
  rfl

end Connection
end Geometry
end DifferentialGeometry
