/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.MixedJetProductBound

/-! # Additive estimates for actual mixed jets -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace RicciFlow.Analysis.Calculus
open DifferentialGeometry.Analysis
variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Actual mixed jets of a finite sum are bounded by the sum of the
actual mixed-jet norms, on the original time set. -/
theorem norm_mixed_jet_sum_le
    {J : Set ℝ} {U : Set E} (hJ : UniqueDiffOn ℝ J) (hU : IsOpen U)
    (I : Finset ι) (f : ι → ℝ → E → F)
    (hf : ∀ i ∈ I, ContDiffOn ℝ ∞ (Function.uncurry (f i)) (J ×ˢ U))
    {t : ℝ} (ht : t ∈ J) {x : E} (hx : x ∈ U) (k m : ℕ) :
    ‖iteratedFDeriv ℝ m
      (fun y => iteratedDerivWithin k (fun s => ∑ i ∈ I, f i s y) J t) x‖ ≤
      ∑ i ∈ I, ‖iteratedFDeriv ℝ m
        (fun y => iteratedDerivWithin k (fun s => f i s y) J t) x‖ := by
  have he : (fun y => iteratedDerivWithin k (fun s => ∑ i ∈ I, f i s y) J t) =ᶠ[𝓝 x]
      (fun y => ∑ i ∈ I, iteratedDerivWithin k (fun s => f i s y) J t) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    apply iteratedDerivWithin_fun_sum ht hJ
    intro i hi
    exact ((hf i hi).comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun s hs => ⟨hs, hy⟩) t ht).of_le (by simp)
  rw [(he.iteratedFDeriv (𝕜 := ℝ) m).self_of_nhds]
  have hF (i : ι) (hi : i ∈ I) : ContDiffAt ℝ m
      (fun y => iteratedDerivWithin k (fun s => f i s y) J t) x :=
    (((time_iteratedDerivWithin_contDiffOn hJ hU (hf i hi) k).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun y hy => ⟨ht, hy⟩)).contDiffAt (hU.mem_nhds hx)).of_le (by simp)
  rw [iteratedFDeriv_fun_sum_apply hF]
  exact norm_sum_le _ _

/-- Actual mixed jets satisfy the additive triangle bound without
extending the time domain. -/
theorem norm_mixed_jet_add_le
    {J : Set ℝ} {U : Set E} (hJ : UniqueDiffOn ℝ J) (hU : IsOpen U)
    {f g : ℝ → E → F}
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (J ×ˢ U))
    (hg : ContDiffOn ℝ ∞ (Function.uncurry g) (J ×ˢ U))
    {t : ℝ} (ht : t ∈ J) {x : E} (hx : x ∈ U) (k m : ℕ) :
    ‖iteratedFDeriv ℝ m
      (fun y => iteratedDerivWithin k (fun s => f s y + g s y) J t) x‖ ≤
      ‖iteratedFDeriv ℝ m (fun y => iteratedDerivWithin k (fun s => f s y) J t) x‖ +
        ‖iteratedFDeriv ℝ m (fun y => iteratedDerivWithin k (fun s => g s y) J t) x‖ := by
  have he : (fun y => iteratedDerivWithin k (fun s => f s y + g s y) J t) =ᶠ[𝓝 x]
      (fun y => iteratedDerivWithin k (fun s => f s y) J t +
        iteratedDerivWithin k (fun s => g s y) J t) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    apply iteratedDerivWithin_fun_add ht hJ
    · exact (hf.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun s hs => ⟨hs, hy⟩) t ht).of_le (by simp)
    · exact (hg.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun s hs => ⟨hs, hy⟩) t ht).of_le (by simp)
  rw [(he.iteratedFDeriv (𝕜 := ℝ) m).self_of_nhds]
  have hF : ContDiffAt ℝ ∞
      (fun y => iteratedDerivWithin k (fun s => f s y) J t) x :=
    ((time_iteratedDerivWithin_contDiffOn hJ hU hf k).comp
    (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun y hy => ⟨ht, hy⟩)).contDiffAt (hU.mem_nhds hx)
  have hG : ContDiffAt ℝ ∞
      (fun y => iteratedDerivWithin k (fun s => g s y) J t) x :=
    ((time_iteratedDerivWithin_contDiffOn hJ hU hg k).comp
    (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun y hy => ⟨ht, hy⟩)).contDiffAt (hU.mem_nhds hx)
  rw [fun_iteratedFDeriv_add_apply (hF.of_le (by simp)) (hG.of_le (by simp))]
  exact norm_add_le _ _

end RicciFlow.Analysis.Calculus
