import Continuation.SignatureDeRhamUnion.Diffeomorph
import Continuation.SignatureDeRhamUnion.Cover

/-! Mayer–Vietoris for the original integration map on an arbitrary union of two open sets. -/
noncomputable section
open Manifold TopologicalSpace
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M]

private def openCopy (W A : Opens M) : Opens W :=
  ⟨Subtype.val ⁻¹' (A : Set M), A.isOpen.preimage continuous_subtype_val⟩

omit [IsManifold I ∞ M] [BoundarylessManifold I M] in
private def copyDiffeomorph {W A : Opens M} (hAW : A ≤ W) (A' : Opens W)
    (hh : ∀ p : W, p ∈ A' ↔ (p : M) ∈ A) : A ≃ₘ⟮I, I⟯ A' where
  toFun q := ⟨Opens.inclusion hAW q, (hh _).mpr q.2⟩
  invFun p := ⟨(p : W), (hh _).mp p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff A' _).mp (contMDiff_inclusion hAW)
  contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff A _).mp
    ((contMDiff_subtype_val (I := I) (U := W)).comp (contMDiff_subtype_val (I := I) (U := A')))

/-- Bijectivity on the two opens and the actual intersection implies bijectivity on their union. -/
theorem isDeRhamIso_sup [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]
    (U V : Opens M) (hU : IsDeRhamIso I U) (hV : IsDeRhamIso I V)
    (hUV : IsDeRhamIso I ↥(U ⊓ V)) : IsDeRhamIso I ↥(U ⊔ V) := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  have : LocallyCompactSpace ↥(U ⊔ V) := (U ⊔ V).isOpen.locallyCompactSpace
  have hcov : openCopy (U ⊔ V) U ⊔ openCopy (U ⊔ V) V = ⊤ :=
    eq_top_iff.mpr fun p _ => Opens.mem_sup.mpr (Opens.mem_sup.mp p.2)
  refine isDeRhamIso_of_sup_eq_top I _ _ hcov ?_ ?_ ?_
  · exact hU.of_diffeomorph (copyDiffeomorph I le_sup_left (openCopy (U ⊔ V) U) fun _ => Iff.rfl)
  · exact hV.of_diffeomorph (copyDiffeomorph I le_sup_right (openCopy (U ⊔ V) V) fun _ => Iff.rfl)
  · exact hUV.of_diffeomorph (copyDiffeomorph I (inf_le_left.trans le_sup_left)
      (openCopy (U ⊔ V) U ⊓ openCopy (U ⊔ V) V) fun _ => Iff.rfl)

end IndexTheory.DeRham
