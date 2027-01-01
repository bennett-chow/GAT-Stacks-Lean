import IndexTheory.Index.CompactErrorEstimate
import Mathlib.Analysis.LocallyConvex.HahnBanach

/-!
# Compact-error estimates on Banach domains

The compact-error argument does not require a Hilbert domain. Its finite kernel
has a continuous linear complement by Hahn–Banach; the injective estimate on
that complement supplies closed range. The actual cokernel is still a separate
obligation. These results are suitable for the finite-p Sobolev realization.
-/

noncomputable section
namespace IndexTheory.Index

open Topology
open scoped NNReal

variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- Restriction to any algebraic complement of the actual kernel preserves
exactly the original range. No orthogonality is needed. -/
theorem range_domRestrict_ker_complement (D : E →L[𝕜] F) (Q : Submodule 𝕜 E)
    (hQ : IsCompl D.ker Q) : (D.domRestrict Q).range = D.range := by
  apply le_antisymm (D.range_domRestrict_le_range _)
  rintro y ⟨x, rfl⟩
  obtain ⟨k, q, hk, hq, rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.mp hQ.codisjoint x
  refine ⟨⟨q, hq⟩, ?_⟩
  change D q = D (k + q)
  rw [map_add, show D k = 0 from hk, zero_add]

/-- Banach-domain Peetre consequence: finite-kernel complement plus the actual
compact-error estimate proves closed range. -/
theorem isClosed_range_of_banach_compact_error [CompleteSpace E]
    (D : E →L[𝕜] F) (J : E →L[𝕜] G) (hJ : IsCompactOperator J)
    (C : ℝ≥0) (hbound : ∀ u, ‖u‖ ≤ C * (‖D u‖ + ‖J u‖)) :
    IsClosed (D.range : Set F) := by
  let : FiniteDimensional 𝕜 D.ker := finiteDimensional_ker_of_compact_error D J hJ C hbound
  obtain ⟨Q, hQ⟩ := (Submodule.ClosedComplemented.of_finiteDimensional D.ker).exists_isTopCompl
  let : CompleteSpace Q := hQ.isClosed'.completeSpace_coe
  obtain ⟨K, hK⟩ := antilipschitz_of_injective_compact_error
    (D.domRestrict Q) (J.comp Q.subtypeL)
    (LinearMap.injective_domRestrict_iff.mpr hQ.isCompl.disjoint.symm)
    (hJ.comp_clm Q.subtypeL) C (fun u => hbound (u : E))
  have hclosed := hK.isClosed_range (D.domRestrict Q).uniformContinuous
  change IsClosed ((D.domRestrict Q).range : Set F) at hclosed
  rwa [range_domRestrict_ker_complement D Q hQ.isCompl] at hclosed

/-- The actual Banach-domain operator is Fredholm once finiteness of its actual
quotient cokernel is supplied in addition to the compact-error estimate. -/
theorem isFredholm_of_banach_compact_error_of_finite_coker
    [CompleteSpace E] [CompleteSpace F]
    (D : E →L[𝕜] F) (J : E →L[𝕜] G) (hJ : IsCompactOperator J)
    (C : ℝ≥0) (hbound : ∀ u, ‖u‖ ≤ C * (‖D u‖ + ‖J u‖))
    [FiniteDimensional 𝕜 (F ⧸ D.range)] : ContinuousLinearMap.IsFredholm D := by
  have hclosed := isClosed_range_of_banach_compact_error D J hJ C hbound
  let : CompleteSpace D.range := hclosed.completeSpace_coe
  let : FiniteDimensional 𝕜 D.ker := finiteDimensional_ker_of_compact_error D J hJ C hbound
  refine ⟨?_, hclosed, inferInstance, inferInstance,
    Submodule.ClosedComplemented.of_finiteDimensional D.ker⟩
  rw [isStrictMap_iff_isQuotientMap_rangeFactorization]
  exact D.rangeRestrict.isQuotientMap D.toLinearMap.surjective_rangeRestrict

end IndexTheory.Index
