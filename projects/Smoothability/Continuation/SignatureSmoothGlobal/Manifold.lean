import Continuation.SignatureSmoothGlobal.Charts
import Continuation.SignatureSmoothDirected.ConvexOpens

/-! The actual smooth-to-ordinary singular homology comparison on every boundaryless model. -/
noncomputable section
open Manifold Set TopologicalSpace
open scoped Manifold ContDiff
namespace IndexTheory.DeRham
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]

private theorem iso_chart_open (x : M) (U : Opens M) (hU : (U : Set M) ⊆ (chartAt H x).source) :
    IsSmoothToSingularIso I U := fun k =>
  (smoothToSingularHomologyMap_bijective_iff_of_diffeomorph (chartDiffeomorph I x U hU) k).mpr
    (smoothToSingularHomologyMap_bijective_open_normedSpace (chartImage I x U) k)

private theorem iso_fin_chart_union {α : Type*} (s : Finset α) :
    ∀ W : α → Opens M, (∀ a ∈ s, ∃ x, (W a : Set M) ⊆ (chartAt H x).source) →
      IsSmoothToSingularIso I (s.sup W : Opens M) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro W _
    rw [Finset.sup_empty]
    let _ : IsEmpty (⊥ : Opens M) := ⟨fun x => x.2⟩
    exact fun k => smoothToSingularHomologyMap_bijective_of_totallyDisconnected k
  | @insert a s ha ih =>
    intro W hW
    obtain ⟨x, hx⟩ := hW a (Finset.mem_insert_self a s)
    rw [Finset.sup_insert]
    have hl := iso_chart_open I x (W a) hx
    have hr := ih W fun b hb => hW b (Finset.mem_insert_of_mem hb)
    have hi := ih (fun b => W a ⊓ W b) fun _ _ => ⟨x, fun _ hy => hx hy.1⟩
    have he : s.sup (fun b => W a ⊓ W b) = W a ⊓ s.sup W := by
      simp only [Finset.sup_eq_iSup, inf_iSup₂_eq]
    rw [he] at hi
    exact smoothToSingularHomologyMap_bijective_sup (W a) (s.sup W) hl hr hi

/-- The top open submanifold, with the induced charts, identifies with the original space. -/
def topDiffeomorph :
    (⊤ : Opens M) ≃ₘ⟮I, I⟯ M where
  toFun := Subtype.val
  invFun x := ⟨x, Opens.mem_top x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := contMDiff_subtype_val
  contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff (⊤ : Opens M) _).mp contMDiff_id

variable (M) in
/-- Forgetting smoothness induces an isomorphism on real singular homology in each degree.
The chart cover and compact support of chains suffice without compactness of the manifold. -/
theorem smoothToSingularHomologyMap_bijective (k : ℕ) :
    Function.Bijective (smoothToSingularHomologyMap (I := I) (M := M) k) := by
  classical
  let U (x : M) : Opens M := ⟨(chartAt H x).source, (chartAt H x).open_source⟩
  let V (s : Finset M) : Opens M := s.sup U
  apply (smoothToSingularHomologyMap_bijective_iff_of_diffeomorph (topDiffeomorph I (M := M)) k).mp
  apply smoothToSingularHomologyMap_bijective_of_directed_open_cover V ⊤
    (Finset.monotone_sup U) (fun _ => le_top)
  · intro x
    exact ⟨{x.val}, (Finset.le_sup (f := U) (Finset.mem_singleton_self x.val))
      (mem_chart_source H x.val)⟩
  · intro s
    exact iso_fin_chart_union I s U (fun x _ => ⟨x, subset_rfl⟩) k

/-- The canonical real homology equivalence has the given forgetful map as its forward map. -/
def smoothToSingularHomologyEquiv (k : ℕ) :
    smoothSingularHomology I M k ≃ₗ[ℝ]
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) k).obj
        (ModuleCat.of ℝ (ULift.{0} ℝ))).obj (TopCat.of M)) :=
  LinearEquiv.ofBijective (smoothToSingularHomologyMap (I := I) (M := M) k)
    (smoothToSingularHomologyMap_bijective I M k)

end IndexTheory.DeRham
