/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-! # Local diffeomorphisms from the original open-subset inclusions -/

public section
noncomputable section

open Set Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Smoothability

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The inclusion of an actual open subset is a smooth local diffeomorphism. -/
theorem isLocalDiffeomorph_subtypeVal (U : Opens M) :
    IsLocalDiffeomorph I I ∞ (Subtype.val : U → M) := by
  intro x
  let : Nonempty U := ⟨x⟩
  let φ := U.isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
    (Subtype.val : U → M)
  have hφ : (φ : U → M) = Subtype.val :=
    U.isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_apply _
  have hinv : ContMDiffOn I I ∞ φ.symm φ.target := by
    intro y hy
    apply ContMDiffAt.contMDiffWithinAt
    apply (ContMDiffAt.subtypeVal_comp_iff U φ.symm y).mp
    apply (contMDiffAt_id : ContMDiffAt I I ∞ (id : M → M) y).congr_of_eventuallyEq
    filter_upwards [φ.open_target.mem_nhds hy] with z hz
    change (φ.symm z : M) = z
    rw [← hφ]
    exact φ.right_inv hz
  let ψ : PartialDiffeomorph I I U M ∞ :=
    { toPartialEquiv := φ.toPartialEquiv
      open_source := φ.open_source
      open_target := φ.open_target
      contMDiffOn_toFun := by
        change ContMDiffOn I I ∞ (φ : U → M) φ.source
        rw [hφ]
        exact contMDiff_subtype_val.contMDiffOn
      contMDiffOn_invFun := hinv }
  have hs : x ∈ ψ.source := by
    change x ∈ φ.source
    simp [φ]
  exact TauCeti.isLocalDiffeomorphAt_of_eqOn (Φ := ψ) hs
    (fun z _ => congrFun hφ.symm z)

end Smoothability
