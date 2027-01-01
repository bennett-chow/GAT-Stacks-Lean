/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! # Ambient partial maps for a retained open-core diffeomorphism -/
noncomputable section
open Set Function Manifold
open scoped Manifold ContDiff Topology
namespace RicciFlow.Topology.Manifold
variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace H' N]

/-- Extend the maps of an open-core diffeomorphism to ambient functions. The
arbitrary values outside the cores have no effect on the partial equivalence. -/
def corePartialDiffeomorph
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (Φ : Diffeomorph I J U V ∞) (x₀ : M) (y₀ : N) :
    PartialDiffeomorph I J M N ∞ where
  toFun := (Subtype.val : U → M).extend (fun x : U => (Φ x).val) (fun _ => y₀)
  invFun := (Subtype.val : V → N).extend (fun y : V => (Φ.symm y).val) (fun _ => x₀)
  source := U
  target := V
  map_source' := by
    rintro x hx
    have he := Subtype.val_injective.extend_apply (fun x : U => (Φ x).val)
      (fun _ => y₀) (⟨x, hx⟩ : U)
    rw [he]
    exact (Φ ⟨x, hx⟩).property
  map_target' := by
    rintro y hy
    rw [Subtype.val_injective.extend_apply _ _ (⟨y, hy⟩ : V)]
    exact (Φ.symm ⟨y, hy⟩).property
  left_inv' := by
    rintro x hx
    rw [Subtype.val_injective.extend_apply _ _ (⟨x, hx⟩ : U),
      Subtype.val_injective.extend_apply]
    simp
  right_inv' := by
    rintro y hy
    rw [Subtype.val_injective.extend_apply _ _ (⟨y, hy⟩ : V),
      Subtype.val_injective.extend_apply]
    simp
  open_source := U.isOpen
  open_target := V.isOpen
  contMDiffOn_toFun := by
    intro x hx
    apply ContMDiffAt.contMDiffWithinAt
    rw [← contMDiffAt_subtype_iff (x := (⟨x, hx⟩ : U))]
    simpa only [Subtype.val_injective.extend_apply, Function.comp_def] using
      (contMDiff_subtype_val.comp Φ.contMDiff).contMDiffAt (x := (⟨x, hx⟩ : U))
  contMDiffOn_invFun := by
    intro y hy
    apply ContMDiffAt.contMDiffWithinAt
    rw [← contMDiffAt_subtype_iff (x := (⟨y, hy⟩ : V))]
    simpa only [Subtype.val_injective.extend_apply, Function.comp_def] using
      (contMDiff_subtype_val.comp Φ.symm.contMDiff).contMDiffAt (x := (⟨y, hy⟩ : V))

end RicciFlow.Topology.Manifold
