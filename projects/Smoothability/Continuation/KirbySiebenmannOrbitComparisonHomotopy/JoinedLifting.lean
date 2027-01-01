import Continuation.KirbySiebenmannOrbitComparisonHomotopy.Unique
import Continuation.KirbySiebenmannOrbitComparisonHomotopy.Extension
import Continuation.KirbySiebenmannBarFiberFibration.Transport

/-! Relative lifts of joined frames across every simplicial monomorphism. -/
noncomputable section
open CategoryTheory SSet Opposite HomotopicalAlgebra
open SSet.modelCategoryQuillen
open scoped Simplicial
namespace Smoothability.TopologicalHomeomorphismFamily
variable (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]

private def topFrameProjection : homogeneousEG (simplicial F) ⟶ topHomogeneousPLOrbits F :=
  homogeneousOrbitProjection (simplicial F) (fun n => simplexPLSubgroup F n.unop)
    (fun f _ h => simplexPullback_mem_plSubgroup F f.unop h)

private theorem exists_frame (n : ℕ) (b : Δ[n] ⟶ topHomogeneousPLOrbits F) :
    ∃ s : Δ[n] ⟶ homogeneousEG (simplicial F), s ≫ topFrameProjection F = b := by
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective
    (s := homogeneousRightSubgroup n (simplexPLSubgroup F ⦋n⦌)) (SSet.yonedaEquiv b)
  let g : (homogeneousEG (simplicial F)) _⦋n⦌ := a
  have h₁ := SSet.yonedaEquiv_symm_comp (n := ⦋n⦌) g (topFrameProjection F)
  have h₂ := congrArg (SSet.yonedaEquiv (X := topHomogeneousPLOrbits F) (n := ⦋n⦌)).symm ha
  exact ⟨SSet.yonedaEquiv.symm g, h₁.trans (h₂.trans (Equiv.symm_apply_apply _ _))⟩

/-- The joined-frame projection lifts against every simplicial monomorphism. On
each generating boundary the coordinate to extend is in the actual contracted
Kan simplicial group EH. -/
theorem joinedFrameProjection_rlp_monomorphisms :
    (MorphismProperty.monomorphisms SSet).rlp (joinedFrameProjection F) := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  exact lifting_of_framed_fibers (boundary n).ι (topFrameProjection F) (joinedFrameProjection F)
    (K := homogeneousEG (plSimplicial F)) (fun d => joinedFrameCoordinate F d.unop)
    (joinedFrameCoordinate_map F) (fun d => joinedFrameCoordinate_projection F d.unop)
    (fun d => joinedFrameCoordinate_unique F d.unop) (exists_frame F n)
    (fun f => HornTransport.extension_of_kan_contraction _ (homogeneousContraction (plSimplicial F))
      (boundary n).ι f)

end Smoothability.TopologicalHomeomorphismFamily
