import Continuation.SignatureSupportedPeriod.Local
import Continuation.SignatureDeRhamLocal.Coordinates
import Continuation.SignatureFormCalculus.IntegralLinear
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Top-degree forms are sums of forms supported in a finite chart cover. -/
noncomputable section
open Filter Manifold Bundle Set DifferentialGeometry DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff Topology BigOperators
namespace IndexTheory.DeRham

section Scale

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ}

theorem contMDiff_smoothScale_section (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (α : DifferentialForm I M k) :
    ContMDiff I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] ℝ) x (f x • α x)) := by
  intro x₀
  let e := trivializationAt (E [⋀^Fin k]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin k) E (TangentSpace I) ℝ (Bundle.Trivial M ℝ)) x₀
  have hx₀ : x₀ ∈ e.baseSet := mem_baseSet_trivializationAt (E [⋀^Fin k]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin k) E (TangentSpace I) ℝ (Bundle.Trivial M ℝ)) x₀
  rw [Bundle.Trivialization.contMDiffAt_section_iff e hx₀]
  have hs' : ContMDiffAt I 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ) ∞ (fun x => (e ⟨x, α x⟩).2) x₀ :=
    (Bundle.Trivialization.contMDiffAt_section_iff e hx₀).mp (α.contMDiff_toFun x₀)
  refine ((hf x₀).smul hs').congr_of_eventuallyEq ?_
  exact eventually_of_mem (e.open_baseSet.mem_nhds hx₀)
    (fun x hx => (e.linear ℝ hx).map_smul (f x) (α x))

/-- A differential form multiplied by a smooth function. -/
def smoothScaleForm (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (α : DifferentialForm I M k) :
    DifferentialForm I M k :=
  ⟨fun x => f x • α x, contMDiff_smoothScale_section f hf α⟩

theorem smoothScaleForm_apply (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (α : DifferentialForm I M k) (x : M) : smoothScaleForm f hf α x = f x • α x :=
  rfl

theorem formTSupport_smoothScaleForm_subset (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (α : DifferentialForm I M k) : formTSupport (smoothScaleForm f hf α) ⊆ tsupport f := by
  refine closure_mono fun x hx => ?_
  intro h0
  apply hx
  change f x • α x = 0
  rw [h0, zero_smul]

end Scale

section Cover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ}

variable (I M k) in
/-- The forms whose closed support lies in `U`. -/
def formsSupportedIn (U : Set M) : Submodule ℝ (DifferentialForm I M k) where
  carrier := {α | formTSupport α ⊆ U}
  add_mem' {α β} hα hβ := by
    refine (closure_mono ?_).trans (closure_union.subset.trans (union_subset hα hβ))
    intro x hx
    by_contra h
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at h
    apply hx
    change α x + β x = 0
    rw [h.1, h.2, add_zero]
  zero_mem' := by
    change closure {x | (0 : DifferentialForm I M k) x ≠ 0} ⊆ U
    have h : {x | (0 : DifferentialForm I M k) x ≠ 0} = ∅ := by
      ext x
      simp
    rw [h, closure_empty]
    exact empty_subset _
  smul_mem' c α hα := by
    refine (closure_mono fun x hx => ?_).trans hα
    intro h0
    apply hx
    change c • α x = 0
    rw [h0, smul_zero]

theorem mem_formsSupportedIn {U : Set M} {α : DifferentialForm I M k} :
    α ∈ formsSupportedIn I M k U ↔ formTSupport α ⊆ U :=
  Iff.rfl

theorem differentialForm_finset_sum_apply {ι : Type*} (T : Finset ι)
    (β : ι → DifferentialForm I M k) (x : M) : (∑ i ∈ T, β i) x = ∑ i ∈ T, β i x := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, DifferentialForm.add_apply, ih]

/-- On a compact manifold, the forms supported in the members of an open cover span all forms
(partition of unity). -/
theorem iSup_formsSupportedIn_eq_top [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M]
    {ι : Type*} (U : ι → Set M) (hUo : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ) :
    ⨆ i, formsSupportedIn I M k (U i) = ⊤ := by
  classical
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ U hUo
    (by rw [hcov])
  have hfin := ρ.locallyFinite.finite_nonempty_of_compact
  set T := hfin.toFinset
  rw [eq_top_iff]
  intro α _
  have hα : α = ∑ i ∈ T, smoothScaleForm (ρ i) (ρ i).contMDiff α := by
    apply ContMDiffSection.ext
    intro x
    rw [differentialForm_finset_sum_apply]
    simp only [smoothScaleForm_apply]
    rw [← Finset.sum_smul]
    have h1 : ∑ i ∈ T, ρ i x = 1 := by
      rw [← finsum_eq_sum_of_support_subset (fun i => ρ i x)]
      · exact ρ.sum_eq_one (mem_univ x)
      · intro i hi
        rw [Set.Finite.coe_toFinset]
        exact ⟨x, hi⟩
    rw [h1, one_smul]
  rw [hα]
  refine Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i ?_
  exact (formTSupport_smoothScaleForm_subset _ _ _).trans (hρ i)

end Cover
end IndexTheory.DeRham
