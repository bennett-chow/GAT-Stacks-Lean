/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Topology.Separation.Hausdorff

/-! # Continuity of Hilbert-space-valued maps with compact range -/

noncomputable section
open Set Filter Topology

namespace InnerProductSpace
variable {𝕜 : Type*} [RCLike 𝕜] {X H : Type*} [TopologicalSpace X]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Weak continuity implies norm continuity when the range lies in a norm-compact set. -/
theorem continuous_of_compact_range_inner (k : X → H) {K : Set H} (hK : IsCompact K)
    (hk : ∀ x, k x ∈ K) (hw : ∀ u : H, Continuous (fun x => inner 𝕜 (k x) u)) :
    Continuous k := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let J : K → (H → 𝕜) := fun x u => inner 𝕜 (x : H) u
  have hJc : Continuous J := continuous_pi (fun u => continuous_subtype_val.inner continuous_const)
  have hJi : Function.Injective J := by
    intro x y h
    apply Subtype.ext
    exact ext_inner_right 𝕜 (congrFun h)
  have hkc : Continuous (fun x => (⟨k x, hk x⟩ : K)) :=
    (hJc.isClosedEmbedding hJi).isEmbedding.continuous_iff.mpr (continuous_pi hw)
  exact continuous_subtype_val.comp hkc
end InnerProductSpace
