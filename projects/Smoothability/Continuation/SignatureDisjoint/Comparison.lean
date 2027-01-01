import Continuation.SignatureDisjoint.FormClasses
import Continuation.SignatureDisjoint.SmoothClasses
import Continuation.SignatureDeRhamUnion.QuasiIso

/-! Actual integration on a pairwise disjoint union is the product of the component maps. -/
noncomputable section
open Set Function TopologicalSpace DifferentialGeometry DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff
namespace IndexTheory.DeRham

variable {E H N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [BoundarylessManifold I N]

/-- The de Rham homomorphism commutes with the disjoint-union isomorphisms of de Rham and of
smooth singular cohomology. -/
theorem sdjCohomologyEquiv_deRhamHom {ι : Type*} {U : ι → Opens N}
    (hU : Pairwise (Disjoint on U)) (n : ℕ)
    (c : deRhamCohomology (IM := I) (M := (⨆ i, U i : Opens N)) n) :
    sdjCohomologyEquiv I hU n (deRhamHom n c) =
      fun i => deRhamHom n (djCohomologyEquiv I hU n c i) := by
  funext i
  exact (deRhamHom_naturality (Opens.inclusion (le_iSup U i))
    (contMDiff_inclusion _) n c).symm

/-- If each of the pairwise disjoint open sets `U i` is de Rham, so is `⨆ i, U i`
(any index type). -/
theorem isDeRhamIso_iSup_of_pairwiseDisjoint {ι : Type*} {U : ι → Opens N}
    (hU : Pairwise (Disjoint on U)) (hUi : ∀ i, IsDeRhamIso I (U i)) :
    IsDeRhamIso I (⨆ i, U i : Opens N) := by
  intro k
  have hcomm : (sdjCohomologyEquiv I hU k) ∘ (deRhamHom (I := I) (M := (⨆ i, U i : Opens N)) k) =
      (fun (x : ∀ i, deRhamCohomology (IM := I) (M := U i) k) i => deRhamHom k (x i)) ∘
        (djCohomologyEquiv I hU k) :=
    funext (sdjCohomologyEquiv_deRhamHom I hU k)
  have hpi : Function.Bijective
      (fun (x : ∀ i, deRhamCohomology (IM := I) (M := U i) k) i => deRhamHom k (x i)) := by
    constructor
    · intro x y hxy
      funext i
      exact (hUi i k).1 (congrFun hxy i)
    · intro y
      choose x hx using fun i => (hUi i k).2 (y i)
      exact ⟨x, funext hx⟩
  refine ((sdjCohomologyEquiv I hU k).bijective.of_comp_iff' _).mp ?_
  rw [hcomm]
  exact hpi.comp (djCohomologyEquiv I hU k).bijective

end IndexTheory.DeRham
