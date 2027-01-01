/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # Local equality preserves actual mixed jets on a cylinder -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology
namespace RicciFlow.Analysis.Calculus
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Equality of fields on a time set times an open spatial set preserves all
actual mixed jets there, without requiring regularity or extending the time set. -/
theorem mixed_jet_congr_on_cylinder
    {J : Set ℝ} {U : Set E} (hU : IsOpen U) {f g : ℝ → E → F}
    (hfg : EqOn (Function.uncurry f) (Function.uncurry g) (J ×ˢ U))
    (k m : ℕ) {t : ℝ} (ht : t ∈ J) {x : E} (hx : x ∈ U) :
    iteratedFDeriv ℝ m (fun y => iteratedDerivWithin k (fun s => f s y) J t) x =
      iteratedFDeriv ℝ m (fun y => iteratedDerivWithin k (fun s => g s y) J t) x := by
  have heq : (fun y => iteratedDerivWithin k (fun s => f s y) J t) =ᶠ[𝓝 x]
      (fun y => iteratedDerivWithin k (fun s => g s y) J t) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact iteratedDerivWithin_congr (s := J) (f := fun s => f s y)
      (g := fun s => g s y) (fun s hs => hfg (x := (s, y)) ⟨hs, hy⟩) ht
  exact (heq.iteratedFDeriv ℝ m).self_of_nhds

end RicciFlow.Analysis.Calculus
