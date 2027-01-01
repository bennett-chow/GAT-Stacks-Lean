/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.MixedJetCommutation

/-! # Restricting actual mixed jets to the same closed subslab -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace RicciFlow.Analysis.Calculus
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Actual finite time jets agree on a uniquely differentiable subdomain
of the original time domain. -/
theorem iteratedDerivWithin_restrict {J I : Set ℝ} (hsub : I ⊆ J)
    (hI : UniqueDiffOn ℝ I) (hJ : UniqueDiffOn ℝ J) {f : ℝ → F}
    (k : ℕ) (hf : ContDiffOn ℝ k f J) {t : ℝ} (ht : t ∈ I) :
    iteratedDerivWithin k f I t = iteratedDerivWithin k f J t := by
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
    iteratedDerivWithin_eq_iteratedFDerivWithin,
    iteratedFDerivWithin_subset hsub hI hJ hf ht]

/-- Restriction to a closed subslab preserves every actual mixed jet on
the original open spatial domain, including the new slab endpoints. -/
theorem mixed_jet_time_restrict {J I : Set ℝ} (hsub : I ⊆ J)
    (hI : UniqueDiffOn ℝ I) (hJ : UniqueDiffOn ℝ J) {U : Set E} (hU : IsOpen U)
    {f : ℝ → E → F} (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (J ×ˢ U))
    {t : ℝ} (ht : t ∈ I) {x : E} (hx : x ∈ U) (k m : ℕ) :
    iteratedFDeriv ℝ m (fun y => iteratedDerivWithin k (fun s => f s y) I t) x =
      iteratedFDeriv ℝ m (fun y => iteratedDerivWithin k (fun s => f s y) J t) x := by
  have he : (fun y => iteratedDerivWithin k (fun s => f s y) I t) =ᶠ[𝓝 x]
      (fun y => iteratedDerivWithin k (fun s => f s y) J t) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    apply iteratedDerivWithin_restrict hsub hI hJ k _ ht
    exact (hf.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun s hs => ⟨hs, hy⟩)).of_le (by simp)
  exact (he.iteratedFDeriv (𝕜 := ℝ) m).self_of_nhds

end RicciFlow.Analysis.Calculus
