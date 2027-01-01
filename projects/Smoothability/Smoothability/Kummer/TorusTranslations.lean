/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.TorusSmooth

/-! # Smooth translations in the original torus quotient atlas -/

public section
noncomputable section

open Set Topology Filter
open scoped Manifold ContDiff

namespace Smoothability.Kummer

/-- Translations are holomorphic for the atlas descended through the original lattice map. -/
theorem contMDiff_torus_addLeft (a : Torus) :
    ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ (fun x : Torus => a + x) := by
  obtain ⟨b, rfl⟩ := torusProjection_surjective a
  intro x
  obtain ⟨z, rfl⟩ := torusProjection_surjective x
  have hπ := isLocalDiffeomorph_torusProjection z
  have ht : ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞
      (fun w : ℂ × ℂ => b + w) := (contDiff_const.add contDiff_id).contMDiff
  have hc := contMDiff_torusProjection.contMDiffAt.comp _
    (ht.contMDiffAt.comp _ hπ.contMDiffAt_localInverse)
  apply hc.congr_of_eventuallyEq
  filter_upwards [hπ.localInverse_eventuallyEq_right] with y hy
  change torusProjection b + y = torusProjection (b + hπ.localInverse y)
  rw [map_add]
  exact congrArg (fun t => torusProjection b + t) hy.symm

/-- Translation is an actual diffeomorphism of the torus, with its original point map. -/
@[expose] def torusTranslation (a : Torus) :
    Torus ≃ₘ^∞⟮𝓘(ℂ, ℂ × ℂ), 𝓘(ℂ, ℂ × ℂ)⟯ Torus where
  toEquiv := (Homeomorph.addLeft a).toEquiv
  contMDiff_toFun := contMDiff_torus_addLeft a
  contMDiff_invFun := contMDiff_torus_addLeft (-a)

end Smoothability.Kummer
