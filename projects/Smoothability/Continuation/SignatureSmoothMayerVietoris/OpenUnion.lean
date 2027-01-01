import Continuation.SignatureSmoothMayerVietoris.Comparison
import Continuation.SignatureSmoothMayerVietoris.Diffeomorph

/-! The actual smooth-to-continuous homology comparison on the union of two open subsets. -/

noncomputable section
open Manifold CategoryTheory CategoryTheory.Limits TopologicalSpace Function AlgebraicTopology
open scoped Manifold ContDiff
namespace IndexTheory.DeRham

section Sup

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]

/-- An open set `Z ≤ W` of `M` is diffeomorphic to its copy `Z'` inside the open submanifold
`W`. -/
private def opensCopyDiffeo {W Z : Opens M} (hZW : Z ≤ W) (Z' : Opens W)
    (hZ : ∀ p : W, p ∈ Z' ↔ (p : M) ∈ Z) : Z ≃ₘ⟮I, I⟯ Z' where
  toFun q := ⟨Opens.inclusion hZW q, (hZ _).mpr q.2⟩
  invFun p := ⟨(p : W), (hZ p).mp p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff Z' _).mp (contMDiff_inclusion hZW)
  contMDiff_invFun := by
    apply (ContMDiff.subtypeVal_comp_iff Z _).mp
    exact (contMDiff_subtype_val (I := I) (U := W)).comp
      (contMDiff_subtype_val (I := I) (U := Z'))

/-- An open set `Z` of `M`, seen as an open set of the open submanifold `W`. -/
private def opensCopy (W Z : Opens M) : Opens W :=
  ⟨Subtype.val ⁻¹' (Z : Set M), Z.isOpen.preimage continuous_subtype_val⟩

/-- **Mayer–Vietoris step for the comparison.** If the smooth-to-continuous homology comparison
is bijective in every degree on the open sets `U`, `V` and `U ⊓ V`, then it is bijective on
`U ⊔ V`. -/
theorem smoothToSingularHomologyMap_bijective_sup (U V : Opens M)
    (hU : ∀ k, Function.Bijective (smoothToSingularHomologyMap (I := I) (M := U) k))
    (hV : ∀ k, Function.Bijective (smoothToSingularHomologyMap (I := I) (M := V) k))
    (hUV : ∀ k, Function.Bijective
      (smoothToSingularHomologyMap (I := I) (M := (U ⊓ V : Opens M)) k)) (k : ℕ) :
    Function.Bijective (smoothToSingularHomologyMap (I := I) (M := (U ⊔ V : Opens M)) k) := by
  have hcov : opensCopy (U ⊔ V) U ⊔ opensCopy (U ⊔ V) V = ⊤ :=
    eq_top_iff.mpr fun p _ => Opens.mem_sup.mpr (Opens.mem_sup.mp p.2)
  refine smoothToSingularHomologyMap_bijective_of_sup_eq_top (opensCopy (U ⊔ V) U)
    (opensCopy (U ⊔ V) V) hcov (fun n => ?_) (fun n => ?_) (fun n => ?_) k
  · exact (smoothToSingularHomologyMap_bijective_iff_of_diffeomorph
      (opensCopyDiffeo (I := I) (le_sup_left : U ≤ U ⊔ V) (opensCopy (U ⊔ V) U)
        fun _ => Iff.rfl) n).mp (hU n)
  · exact (smoothToSingularHomologyMap_bijective_iff_of_diffeomorph
      (opensCopyDiffeo (I := I) (le_sup_right : V ≤ U ⊔ V) (opensCopy (U ⊔ V) V)
        fun _ => Iff.rfl) n).mp (hV n)
  · exact (smoothToSingularHomologyMap_bijective_iff_of_diffeomorph
      (opensCopyDiffeo (I := I) (inf_le_left.trans le_sup_left : U ⊓ V ≤ U ⊔ V)
        (opensCopy (U ⊔ V) U ⊓ opensCopy (U ⊔ V) V) fun _ => Iff.rfl) n).mp (hUV n)

end Sup

end IndexTheory.DeRham
