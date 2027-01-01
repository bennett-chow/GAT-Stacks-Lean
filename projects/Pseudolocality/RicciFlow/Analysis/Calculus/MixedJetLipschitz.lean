/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.ProductMeanValue
import RicciFlow.Analysis.Calculus.MixedJetCommutation

/-! # Closed-time Lipschitz estimates for actual mixed jets -/
set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff NNReal
namespace RicciFlow.Analysis.Calculus
open DifferentialGeometry.Analysis
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Differentiating an actual spatial/time jet within the original slab raises
its time order, including at the original slab endpoints. -/
theorem derivWithin_mixed_jet
    {J : Set ℝ} {U : Set E} (hJ : UniqueDiffOn ℝ J)
    (hacc : J ⊆ closure (interior J)) (hU : IsOpen U)
    {f : ℝ → E → F} (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (J ×ˢ U))
    (k m : ℕ) {t : ℝ} (ht : t ∈ J) {x : E} (hx : x ∈ U) :
    derivWithin (fun s => iteratedFDeriv ℝ m
      (fun y => iteratedDerivWithin k (fun r => f r y) J s) x) J t =
      iteratedFDeriv ℝ m
        (fun y => iteratedDerivWithin (k + 1) (fun r => f r y) J t) x := by
  have he : EqOn (fun s => iteratedFDeriv ℝ m
      (fun y => iteratedDerivWithin k (fun r => f r y) J s) x)
      (fun s => iteratedDerivWithin k (fun r => iteratedFDeriv ℝ m (f r) x) J s) J :=
    fun s hs => iteratedFDeriv_iteratedDerivWithin_comm hJ hacc hU hf m k hs hx
  rw [derivWithin_congr he (he ht), ← iteratedDerivWithin_succ]
  exact (iteratedFDeriv_iteratedDerivWithin_comm hJ hacc hU hf m (k + 1) ht hx).symm

/-- One extra actual time and spatial jet bound yields a common Lipschitz
constant for a mixed jet on any convex spatial subset of the coordinate domain.
The original time set and its one-sided derivatives are retained. -/
theorem lipschitzOnWith_mixed_jet
    {J : Set ℝ} {U V : Set E} (hJ : UniqueDiffOn ℝ J)
    (hacc : J ⊆ closure (interior J)) (hconvJ : Convex ℝ J)
    (hU : IsOpen U) (hV : Convex ℝ V) (hVU : V ⊆ U)
    {f : ℝ → E → F} (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (J ×ˢ U))
    (k m : ℕ) (T X : ℝ≥0)
    (hT : ∀ t ∈ J, ∀ x ∈ V, ‖iteratedFDeriv ℝ m
      (fun y => iteratedDerivWithin (k + 1) (fun s => f s y) J t) x‖ ≤ T)
    (hX : ∀ t ∈ J, ∀ x ∈ V, ‖iteratedFDeriv ℝ (m + 1)
      (fun y => iteratedDerivWithin k (fun s => f s y) J t) x‖ ≤ X) :
    LipschitzOnWith (T + X)
      (fun p : ℝ × E => iteratedFDeriv ℝ m
        (fun y => iteratedDerivWithin k (fun s => f s y) J p.1) p.2) (J ×ˢ V) := by
  have hc := spatial_iteratedFDeriv_contDiffOn
    (G := fun t y => iteratedDerivWithin k (fun s => f s y) J t) hU
    (time_iteratedDerivWithin_contDiffOn hJ hU hf k) m
  apply lipschitzOnWith_of_partial_bounds
    (f := fun t x => iteratedFDeriv ℝ m
      (fun y => iteratedDerivWithin k (fun s => f s y) J t) x) hconvJ hV T X
  · intro x hx
    exact (hc.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun s hs => ⟨hs, hVU hx⟩)).differentiableOn (by simp)
  · intro t ht x hx
    have hslice := hc.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun y (hy : y ∈ U) => ⟨ht, hy⟩)
    exact (hslice.contDiffAt (hU.mem_nhds (hVU hx))).differentiableAt (by simp)
  · intro t ht x hx
    rw [derivWithin_mixed_jet hJ hacc hU hf k m ht (hVU hx)]
    exact hT t ht x hx
  · intro t ht x hx
    rw [norm_fderiv_iteratedFDeriv]
    exact hX t ht x hx

end RicciFlow.Analysis.Calculus
