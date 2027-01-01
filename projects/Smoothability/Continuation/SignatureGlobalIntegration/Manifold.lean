import Continuation.SignatureDisjoint.Comparison
import Continuation.SignatureGlobalIntegration.Local
import Continuation.SignatureGlobalIntegration.Exhaustion
import Continuation.SignatureSmoothGlobal.Manifold

/-! Integration over the original smooth simplices computes cohomology on compact manifolds. -/
noncomputable section
open Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm Set TopologicalSpace
open scoped Manifold ContDiff
namespace IndexTheory.DeRham

theorem isDeRhamIso_opens_normedSpace {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (U : Opens E) : IsDeRhamIso 𝓘(ℝ, E) U :=
  bredon_induction (fun W => IsDeRhamIso 𝓘(ℝ, E) W) isDeRhamIso_of_convex
    (isDeRhamIso_sup 𝓘(ℝ, E))
    (fun U => isDeRhamIso_iSup_of_pairwiseDisjoint 𝓘(ℝ, E) (U := U)) U

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] in
private theorem of_opens_eq {U V : Opens M} (h : U = V) (hU : IsDeRhamIso I U) :
    IsDeRhamIso I V := h ▸ hU

private theorem iso_fin_chart_union {α : Type*} (s : Finset α) :
    ∀ W : α → Opens M, (∀ a ∈ s, ∃ x, (W a : Set M) ⊆ (chartAt H x).source) →
      IsDeRhamIso I (⨆ a ∈ s, W a : Opens M) := by
  have hchart (x : M) (U : Opens M) (hU : (U : Set M) ⊆ (chartAt H x).source) :
      IsDeRhamIso I U :=
    (isDeRhamIso_opens_normedSpace (chartImage I x U)).of_diffeomorph
      (chartDiffeomorph I x U hU).symm
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro W _
    have : IsEmpty (⨆ a ∈ (∅ : Finset α), W a : Opens M) := ⟨fun p => by
      obtain ⟨a, ha⟩ := Opens.mem_iSup.mp p.2
      obtain ⟨h, _⟩ := Opens.mem_iSup.mp ha
      exact Finset.notMem_empty a h⟩
    exact isDeRhamIso_of_isEmpty I
  | @insert a s ha ih =>
    intro W hW
    obtain ⟨x, hx⟩ := hW a (Finset.mem_insert_self a s)
    refine of_opens_eq I (Finset.iSup_insert a s W).symm ?_
    refine isDeRhamIso_sup I _ _ (hchart x _ hx)
      (ih W fun b hb => hW b (Finset.mem_insert_of_mem hb)) ?_
    exact of_opens_eq I (inf_iSup₂_eq (f := fun b (_ : b ∈ s) => W b) (W a)).symm
      (ih (fun b => W a ⊓ W b) fun b _ => ⟨x, fun y hy => hx hy.1⟩)

/-- The canonical map on a compact Hausdorff smooth manifold with a finite-dimensional
real normed model and intrinsically empty boundary is bijective in every degree. -/
theorem deRhamTheorem (k : ℕ) : Function.Bijective (deRhamHom (I := I) (M := M) k) := by
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun x : M => (chartAt H x).source)
    (fun x : M => chart_source_mem_nhds H x)
  let W : M → Opens M := fun x => ⟨(chartAt H x).source, (chartAt H x).open_source⟩
  have hcov : (⨆ x ∈ t, W x : Opens M) = ⊤ := by
    apply Opens.ext
    simpa [W, Opens.coe_iSup] using ht
  have h := iso_fin_chart_union I t W (fun x _ => ⟨x, subset_rfl⟩)
  exact ((of_opens_eq I hcov h).of_diffeomorph (topDiffeomorph I)) k

/-- The de Rham isomorphism acts by integration over the original smooth simplices. -/
def deRhamEquiv (k : ℕ) :
    deRhamCohomology (IM := I) (M := M) k ≃ₗ[ℝ] smoothSingularCohomology I M k :=
  LinearEquiv.ofBijective (deRhamHom k) (deRhamTheorem I k)
end IndexTheory.DeRham
